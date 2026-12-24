/* ==========================================================================
   Wildwood Survival — game.js
   Tarayıcıda çalışan, 2D pixel art orman hayatta kalma oyunu.

   Bölümler:
     1) Sabitler, yardımcılar, oyun verileri
     2) Ses motoru (WebAudio ile prosedürel efekt ve ambiyans)
     3) Pixel ikonlar ve prosedürel sprite üretimi
     4) Dünya üretimi (arazi, göller, yollar, kaynaklar, çarpışma)
     5) Oyun durumu, kayıt/yükleme, ayarlar
     6) Arayüz (HUD, envanter, üretim, menüler, harita)
     7) Oyuncu, hayatta kalma, kaynak toplama, üretim
     8) Gece yaratıkları, parçacıklar, ışık
     9) Render, ana döngü, giriş olayları, başlatma
   ========================================================================== */
(() => {
  'use strict';

  // ======================================================================
  // 1) SABİTLER, YARDIMCILAR VE OYUN VERİLERİ
  // ======================================================================

  const TILE = 16;                       // Bir karonun dünya pikseli karşılığı
  const MAP_TILES = 144;                 // 144 x 144 karo = 2304 x 2304 dünya pikseli
  const WORLD_PX = MAP_TILES * TILE;
  const MAX_INV = 25;                    // Envanter yuva sayısı (5x5 ızgara; yeni madenler ve aletler için genişletildi)
  const HOTBAR_SIZE = 10;                // Hızlı eşya çubuğu yuva sayısı
  const SAVE_KEY = 'wildwood_save_v1';
  const SETTINGS_KEY = 'wildwood_settings_v1';
  const SAVE_VERSION = 1;
  const AUTOSAVE_INTERVAL = 15;          // Saniye
  const DAY_LENGTH_SEC = 480;            // Tam gün-gece döngüsü (gerçek saniye)
  const GAME_MIN_PER_SEC = 1440 / DAY_LENGTH_SEC;
  const WALK_SPEED = 94;
  const RUN_SPEED = 172;
  const CAMPFIRE_SAFE_RADIUS = 126;      // Yaratıkların giremediği güvenli ateş çemberi
  const CAMPFIRE_LIGHT_RADIUS = 122;
  const TORCH_LIGHT_RADIUS = 92;
  const SHELTER_REST_RADIUS = 88;
  const DEFAULT_SETTINGS = { music: 35, sfx: 70, shake: true, minimap: true, muted: false };
  // Hızlı çubukta önce kullanışlı eşyalar, sonra temel malzemeler görünür.
  // Hızlı çubukta kullanılabilir eşyalar önce gelir; yapılar F ile kurulabilsin diye öne alınır
  // Altın ve elmas aletler taş aletlerden önce gelir; altın cevheri ateş başında F ile külçeye dökülebilsin diye öne alındı
  const HOTBAR_PRIORITY = ['diamond_axe', 'diamond_pickaxe', 'diamond_knife', 'gold_axe', 'gold_pickaxe', 'gold_knife', 'stone_axe', 'stone_pickaxe', 'stone_knife', 'fishing_rod', 'diamond_spear', 'spear', 'wooden_spear', 'torch', 'gold_lantern', 'lantern', 'gold_ore', 'campfire', 'bonfire', 'spike_trap', 'shelter', 'smoke_bomb', 'bandage', 'salve', 'cooked_fish', 'raw_fish', 'fruit', 'fruit_puree', 'herbal_tea', 'wood', 'stone', 'branch', 'fiber', 'gold_bar', 'diamond'];

  // ---------- Küçük matematik / rastgelelik yardımcıları ----------
  const $ = (sel, root = document) => root.querySelector(sel);
  const $$ = (sel, root = document) => Array.from(root.querySelectorAll(sel));
  const clamp = (v, a, b) => (v < a ? a : v > b ? b : v);
  const lerp = (a, b, t) => a + (b - a) * t;
  const smoothstep = (a, b, x) => { const t = clamp((x - a) / (b - a), 0, 1); return t * t * (3 - 2 * t); };
  const easeInOut = (t) => (t < 0.5 ? 2 * t * t : 1 - Math.pow(-2 * t + 2, 2) / 2);
  const pad2 = (n) => (n < 10 ? '0' + n : '' + n);
  const round1 = (n) => Math.round(n * 10) / 10;
  const dist = (ax, ay, bx, by) => Math.hypot(ax - bx, ay - by);

  /** Deterministik, hızlı PRNG (mulberry32). Aynı tohum aynı ormanı üretir. */
  function mulberry32(seed) {
    let a = seed >>> 0;
    return function () {
      a = (a + 0x6D2B79F5) >>> 0;
      let t = a;
      t = Math.imul(t ^ (t >>> 15), t | 1);
      t ^= t + Math.imul(t ^ (t >>> 7), t | 61);
      return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
    };
  }
  const randRange = (rng, a, b) => a + (b - a) * rng();
  const randInt = (rng, a, b) => Math.floor(a + (b - a + 1) * rng());
  const pick = (rng, arr) => arr[Math.floor(rng() * arr.length)];

  /** 2B koordinattan 0..1 arası deterministik gürültü değeri. */
  function hash2(ix, iy, seed = 0) {
    let h = Math.imul(ix | 0, 374761393) ^ Math.imul(iy | 0, 668265263) ^ Math.imul(seed | 0, 362437);
    h = Math.imul(h ^ (h >>> 13), 1274126177);
    h ^= h >>> 16;
    return (h >>> 0) / 4294967296;
  }
  function valueNoise(x, y, seed = 0) {
    const ix = Math.floor(x), iy = Math.floor(y);
    const fx = x - ix, fy = y - iy;
    const ux = fx * fx * (3 - 2 * fx), uy = fy * fy * (3 - 2 * fy);
    const a = hash2(ix, iy, seed), b = hash2(ix + 1, iy, seed);
    const c = hash2(ix, iy + 1, seed), d = hash2(ix + 1, iy + 1, seed);
    return lerp(lerp(a, b, ux), lerp(c, d, ux), uy);
  }
  /** Katmanlı (fractal) gürültü; arazi ve orman yoğunluğu için kullanılır. */
  function fbm(x, y, seed = 0, octaves = 4) {
    let sum = 0, amp = 0.5, freq = 1, norm = 0;
    for (let i = 0; i < octaves; i++) {
      sum += valueNoise(x * freq, y * freq, seed + i * 101) * amp;
      norm += amp;
      amp *= 0.5;
      freq *= 2.03;
    }
    return sum / norm;
  }
  /** 0..1 aralığına normalize edilmiş fbm. */
  const nfbm = (x, y, seed, oct = 4) => clamp((fbm(x, y, seed, oct) - 0.5) * 1.9 + 0.5, 0, 1);

  /** Basit ikili min-heap (A* yol bulma için). */
  class MinHeap {
    constructor() { this.a = []; }
    push(node) {
      const a = this.a; a.push(node);
      let i = a.length - 1;
      while (i > 0) {
        const p = (i - 1) >> 1;
        if (a[p].f <= a[i].f) break;
        [a[p], a[i]] = [a[i], a[p]]; i = p;
      }
    }
    pop() {
      const a = this.a;
      if (!a.length) return null;
      const top = a[0], last = a.pop();
      if (a.length) {
        a[0] = last;
        let i = 0;
        for (;;) {
          const l = i * 2 + 1, r = l + 1; let m = i;
          if (l < a.length && a[l].f < a[m].f) m = l;
          if (r < a.length && a[r].f < a[m].f) m = r;
          if (m === i) break;
          [a[m], a[i]] = [a[i], a[m]]; i = m;
        }
      }
      return top;
    }
    get size() { return this.a.length; }
  }

  // ---------- Eşya, tarif ve kaynak tanımları ----------
  const ITEMS = {
    wood: {
      name: 'Odun', type: 'material', stack: 30,
      desc: 'Kamp ateşi, barınak ve aletler için temel yapı malzemesi. Ağaçları keserek elde edilir.'
    },
    stone: {
      name: 'Taş', type: 'material', stack: 30,
      desc: 'Kayalardan kırılan sert taşlar. Alet, kamp ateşi ve barınak yapımında kullanılır.'
    },
    branch: {
      name: 'Dal', type: 'material', stack: 30,
      desc: 'Yere düşmüş kuru dallar. Meşale ve basit barınak yapımında işe yarar.'
    },
    fiber: {
      name: 'Lif', type: 'material', stack: 30,
      desc: 'Yabani lif otlarından ve çalılardan toplanan dayanıklı bitki lifleri.'
    },
    fruit: {
      name: 'Orman Elması', type: 'food', stack: 15, hunger: 30, heal: 4,
      desc: 'Tatlı ve sulu yabani elma. Yemek açlığını azaltır ve biraz can yeniler.'
    },
    stone_axe: {
      name: 'Taş Balta', type: 'tool', stack: 1, tool: 'axe', tier: 1,
      desc: 'Ağaçlara daha hızlı vurur ve her kesimde +1 fazla odun kazandırır. Envanterdeki en iyi balta otomatik kullanılır.'
    },
    stone_pickaxe: {
      name: 'Taş Kazma', type: 'tool', stack: 1, tool: 'pickaxe', tier: 1,
      desc: 'Kayaları daha hızlı kırar (+1 taş) ve altın damarlarını kazabilir. Elmas damarları için Altın Kazma gerekir. En iyi kazma otomatik kullanılır.'
    },
    campfire: {
      name: 'Kamp Ateşi', type: 'placeable', stack: 1, place: 'campfire',
      desc: 'Hızlı çubukta seçip F ile önüne kur. Yanarken çevresini aydınlatır ve Gölge Dişlerini uzak tutar.'
    },
    torch: {
      name: 'Meşale', type: 'light', stack: 1, light: 92,
      desc: 'Hızlı çubukta seçip F ile yak veya söndür. Yanarken çevrendeki karanlığı aralar; süresi sınırsızdır.'
    },
    shelter: {
      name: 'Basit Barınak', type: 'placeable', stack: 1, place: 'shelter',
      desc: 'Hızlı çubukta seçip F ile önüne kur. Yakınında dinlenirken enerjin daha hızlı dolar ve canın yenilenir.'
    },
    stone_knife: {
      name: 'Taş Bıçak', type: 'tool', stack: 1, tool: 'knife', tier: 1,
      desc: 'Çalı ve lif otlarını hızlı keser, her vuruşta +1 fazla lif kazandırır. Envanterdeki en iyi bıçak otomatik kullanılır.'
    },
    bandage: {
      name: 'Sargı Bezi', type: 'med', stack: 5, heal: 26,
      desc: 'Liften örülmüş temiz bir sargı. Kullanınca canını 26 yeniler.'
    },
    fruit_puree: {
      name: 'Meyve Püresi', type: 'food', stack: 10, hunger: 42, heal: 8,
      desc: 'Ezilmiş orman meyveleri. Açlığını 42 doyurur ve 8 can yeniler.'
    },
    herbal_tea: {
      name: 'Şifalı Çay', type: 'food', stack: 10, hunger: 8, heal: 2, energy: 30,
      desc: 'Lif otuyla demlenen sıcak çay. Enerjini 30 doldurur; biraz açlık ve can verir.'
    },
    lantern: {
      name: 'Yağ Lambası', type: 'light', stack: 1, light: 150,
      desc: 'Meşaleden çok daha güçlü, taşınabilir bir ışık. Hızlı çubukta seçip F ile yak veya söndür.'
    },
    bonfire: {
      name: 'Şenlik Ateşi', type: 'placeable', stack: 1, place: 'bonfire',
      desc: 'Kamp ateşinin büyüğü: daha geniş güvenli çember ve daha güçlü ışık. Hızlı çubukta seçip F ile kur.'
    },
    spear: {
      name: 'Taş Mızrak', type: 'tool', stack: 1, tool: 'spear', attack: 13, defense: 4,
      desc: 'Sivri taş uçlu sağlam bir mızrak. Boşluk/sol tık ile savur; envanterdeyken pençe hasarını 4 azaltır.'
    },
    wooden_spear: {
      name: 'Tahta Mızrak', type: 'tool', stack: 1, tool: 'spear', attack: 8, defense: 2,
      desc: 'Sivri ahşap mızrak. Boşluk/sol tık ile savur; envanterdeyken pençe hasarını 2 azaltır.'
    },
    spike_trap: {
      name: 'Kazıklı Tuzak', type: 'placeable', stack: 1, place: 'trap',
      desc: 'Yere kurulur; yaklaşan Gölge Dişlerine hasar verir ve onları geri iter. Sınırlı dayanıklılığı vardır.'
    },
    raw_fish: {
      name: 'Çiğ Balık', type: 'food', stack: 10, hunger: 12, heal: 2,
      desc: 'Gölden tutulan çiğ balık. Kamp ateşinde pişirirsen çok daha doyurucu olur.'
    },
    cooked_fish: {
      name: 'Kızarmış Balık', type: 'food', stack: 10, hunger: 55, heal: 12,
      desc: 'Ateşte kızarmış balık. Açlığını 55 doyurur ve 12 can yeniler.'
    },
    fishing_rod: {
      name: 'Olta', type: 'tool', stack: 1, tool: 'rod',
      desc: 'Göl kenarında balık tutmak için gerekli. Envanterdeyken su kenarında E ile oltayı atarsın.'
    },
    smoke_bomb: {
      name: 'Duman Bombası', type: 'bomb', stack: 3,
      desc: 'Kullanınca yoğun duman salar; yakındaki Gölge Dişlerini ürkütüp uzaklaştırır.'
    },
    salve: {
      name: 'Şifalı Merhem', type: 'med', stack: 3, heal: 45,
      desc: 'Lif ve meyveden hazırlanan güçlü merhem. Canını 45 yeniler.'
    },
    // ---------- Altın ve elmas çağı: madenler, külçe ve üst seviye aletler ----------
    gold_ore: {
      name: 'Altın Cevheri', type: 'material', stack: 20,
      desc: 'Altın damarlarından kazmayla çıkarılan cevher. Yanan bir ateşin yanında 2 cevher + 1 odun ile Altın Külçe dökülür.'
    },
    gold_bar: {
      name: 'Altın Külçe', type: 'material', stack: 12,
      desc: 'Ateşte dökülmüş saf altın külçesi. Altın aletler, Altın Lamba ve elmas aletlerin sapları için işlenir.'
    },
    diamond: {
      name: 'Elmas', type: 'material', stack: 12,
      desc: 'Yalnızca Altın Kazma veya Elmas Kazma ile kazılabilen elmas damarlarından çıkar. En güçlü aletlerin ana malzemesidir.'
    },
    gold_axe: {
      name: 'Altın Balta', type: 'tool', stack: 1, tool: 'axe', tier: 2,
      desc: 'Altın balta: ağaçları çok daha hızlı keser ve her vuruşta +2 fazla odun kazandırır. En iyi balta otomatik seçilir.'
    },
    gold_pickaxe: {
      name: 'Altın Kazma', type: 'tool', stack: 1, tool: 'pickaxe', tier: 2,
      desc: 'Altın kazma: kayalardan +2 taş, altın damarından +2 cevher çıkarır; elmas damarlarını kırabilen ilk kazmadır.'
    },
    gold_knife: {
      name: 'Altın Bıçak', type: 'tool', stack: 1, tool: 'knife', tier: 2,
      desc: 'Altın bıçak: çalı ve lif otlarını çok hızlı toplar ve her vuruşta +2 fazla lif kazandırır.'
    },
    diamond_axe: {
      name: 'Elmas Balta', type: 'tool', stack: 1, tool: 'axe', tier: 3,
      desc: 'Elmas balta: ağaçları şimşek gibi devirir ve her vuruşta +3 fazla odun kazandırır. En iyi balta otomatik seçilir.'
    },
    diamond_pickaxe: {
      name: 'Elmas Kazma', type: 'tool', stack: 1, tool: 'pickaxe', tier: 3,
      desc: 'Elmas kazma: kayalardan +3 taş, altın damarından +3 cevher, elmas damarından +2 elmas çıkarır. En hızlı kazmadır.'
    },
    diamond_knife: {
      name: 'Elmas Bıçak', type: 'tool', stack: 1, tool: 'knife', tier: 3,
      desc: 'Elmas bıçak: çalı ve lif otlarını şimşek gibi toplar ve her vuruşta +3 fazla lif kazandırır.'
    },
    diamond_spear: {
      name: 'Elmas Mızrak', type: 'tool', stack: 1, tool: 'spear', attack: 24, defense: 8, tier: 3,
      desc: 'Elmas uçlu mızrak: Gölge Dişlerine 24 hasar verir ve envanterdeyken gelen pençe hasarını 8 azaltır.'
    },
    gold_lantern: {
      name: 'Altın Lamba', type: 'light', stack: 1, light: 196,
      desc: 'Altın ve camdan işlenmiş usta yapımı lamba. Meşale ve yağ lambasından çok daha geniş bir alanı aydınlatır.'
    }
  };
  const ITEM_TYPE_LABELS = { material: 'Malzeme', food: 'Yiyecek', med: 'Şifa', tool: 'Alet', placeable: 'Yapı', light: 'Işık', bomb: 'Savunma' };

  // Tariflerin "quest" alanı: ilgili görev tamamlanmadan tarif kilitlidir.
  const RECIPES = [
    {
      id: 'campfire', name: 'Kamp Ateşi', tag: 'Yapı', unique: false,
      desc: 'Yakıldığında ışık saçar, yaratıkları uzak tutar. Odunla yakıtı tazelenebilir.',
      needs: [['wood', 6], ['stone', 5]]
    },
    {
      id: 'stone_axe', name: 'Taş Balta', tag: 'Alet', unique: true, quest: 'first_steps',
      desc: 'Ağaçları hızla keser, her vuruşta ekstra odun verir.',
      needs: [['wood', 4], ['stone', 3], ['fiber', 2]]
    },
    {
      id: 'torch', name: 'Meşale', tag: 'Işık', unique: true, quest: 'light_night',
      desc: 'Gece yanına alabileceğin taşınabilir ışık kaynağı.',
      needs: [['wood', 3], ['fiber', 2]]
    },
    {
      id: 'stone_pickaxe', name: 'Taş Kazma', tag: 'Alet', unique: true, quest: 'solid_ground',
      desc: 'Kayaları hızla kırar, her vuruşta ekstra taş verir.',
      needs: [['wood', 4], ['stone', 4], ['fiber', 2]]
    },
    {
      id: 'stone_knife', name: 'Taş Bıçak', tag: 'Alet', unique: true, quest: 'gatherer',
      desc: 'Çalı ve lif otlarında hızlı toplama; her vuruşta ekstra lif.',
      needs: [['wood', 3], ['stone', 3], ['fiber', 2]]
    },
    {
      id: 'bandage', name: 'Sargı Bezi', tag: 'Şifa', unique: false, quest: 'gatherer',
      desc: 'Canını 26 yenileyen taşınabilir sargı.',
      needs: [['fiber', 4], ['fruit', 2]]
    },
    {
      id: 'shelter', name: 'Basit Barınak', tag: 'Yapı', unique: true, quest: 'first_night',
      desc: 'Yakınında dinlenmeyi güçlendirir; enerji ve can yenilenmesini hızlandırır.',
      needs: [['wood', 14], ['branch', 8], ['fiber', 10], ['stone', 6]]
    },
    {
      id: 'fruit_puree', name: 'Meyve Püresi', tag: 'Yiyecek', unique: false, quest: 'sweet_harvest',
      desc: 'Açlık +42, can +8. Çantanda taşınabilen doyurucu bir atıştırmalık.',
      needs: [['fruit', 4], ['fiber', 2]]
    },
    {
      id: 'herbal_tea', name: 'Şifalı Çay', tag: 'Yiyecek', unique: false, quest: 'sweet_harvest',
      desc: 'Enerji +30, açlık +8, can +2. Yorulduğunda hızlı bir takviye.',
      needs: [['fiber', 3], ['fruit', 2], ['branch', 1]]
    },
    {
      id: 'bonfire', name: 'Şenlik Ateşi', tag: 'Yapı', unique: true, quest: 'warm_home',
      desc: 'Kamp ateşinden daha geniş güvenli çember ve ışık saçar.',
      needs: [['wood', 16], ['stone', 14], ['branch', 4]]
    },
    {
      id: 'lantern', name: 'Yağ Lambası', tag: 'Işık', unique: true, quest: 'craftsman',
      desc: 'Meşaleden güçlü ışık: gece çok daha uzağı aydınlatır.',
      needs: [['wood', 4], ['stone', 5], ['fiber', 3], ['branch', 2]]
    },
    {
      id: 'spear', name: 'Taş Mızrak', tag: 'Techizat', unique: true, quest: 'explorer',
      desc: 'Gölge Dişlerinin pençe hasarını 4 azaltır ve güçlü vurur.',
      needs: [['wood', 5], ['stone', 5], ['fiber', 3], ['branch', 2]]
    },
    {
      id: 'wooden_spear', name: 'Tahta Mızrak', tag: 'Techizat', unique: true,
      desc: 'İlk silahın: Gölge Dişlerine vurur, gelen hasarı 2 azaltır.',
      needs: [['wood', 4], ['branch', 3], ['fiber', 3]]
    },
    {
      id: 'spike_trap', name: 'Kazıklı Tuzak', tag: 'Savunma', unique: false, quest: 'survive_night',
      desc: 'Yaklaşan yaratıklara hasar verip geri iter; birkaç darbeden sonra kırılır.',
      needs: [['wood', 6], ['stone', 6], ['branch', 4]]
    },
    {
      id: 'fishing_rod', name: 'Olta', tag: 'Alet', unique: true,
      desc: 'Su kenarında balık tutmanı sağlar. E ile oltayı atarsın.',
      needs: [['wood', 2], ['fiber', 2], ['branch', 1]]
    },
    {
      id: 'smoke_bomb', name: 'Duman Bombası', tag: 'Savunma', unique: false, quest: 'survive_night',
      desc: 'Yakındaki Gölge Dişlerini ürkütüp uzaklaştıran duman salar.',
      needs: [['fiber', 2], ['branch', 1], ['stone', 1]]
    },
    {
      id: 'salve', name: 'Şifalı Merhem', tag: 'Şifa', unique: false, quest: 'sweet_harvest',
      desc: 'Canını 45 yenileyen güçlü merhem.',
      needs: [['fiber', 3], ['fruit', 2]]
    },
    // ---------- Altın ve elmas tarifleri (yeni görevlerle açılır) ----------
    {
      id: 'gold_pickaxe', name: 'Altın Kazma', tag: 'Alet', unique: true, quest: 'prospect',
      desc: 'Kayalardan +2 taş, altın damarından +2 cevher çıkarır; elmas damarlarını kırabilen ilk kazma.',
      needs: [['gold_bar', 2], ['wood', 4], ['fiber', 2]]
    },
    {
      id: 'gold_axe', name: 'Altın Balta', tag: 'Alet', unique: true, quest: 'gold_rush',
      desc: 'Ağaçlardan her vuruşta +2 odun; kesim hızı taş baltadan belirgin şekilde yüksek.',
      needs: [['gold_bar', 2], ['wood', 4], ['fiber', 2]]
    },
    {
      id: 'gold_knife', name: 'Altın Bıçak', tag: 'Alet', unique: true, quest: 'gold_rush',
      desc: 'Çalı ve lif otlarından her vuruşta +2 lif; toplama hızı taş bıçaktan yüksek.',
      needs: [['gold_bar', 2], ['wood', 2], ['fiber', 2]]
    },
    {
      id: 'gold_lantern', name: 'Altın Lamba', tag: 'Işık', unique: true, quest: 'golden_edge',
      desc: 'Yağ lambasını altınla işleyerek çok daha geniş bir ışık alanı elde et (196 px).',
      needs: [['gold_bar', 2], ['lantern', 1], ['fiber', 2]]
    },
    {
      id: 'diamond_pickaxe', name: 'Elmas Kazma', tag: 'Alet', unique: true, quest: 'golden_edge',
      desc: 'Kayalardan +3 taş, altın damarından +3 cevher, elmas damarından +2 elmas çıkarır.',
      needs: [['diamond', 3], ['gold_bar', 1], ['wood', 4]]
    },
    {
      id: 'diamond_axe', name: 'Elmas Balta', tag: 'Alet', unique: true, quest: 'diamond_hunter',
      desc: 'Ağaçlardan her vuruşta +3 odun; en hızlı kesim.',
      needs: [['diamond', 3], ['gold_bar', 1], ['wood', 4]]
    },
    {
      id: 'diamond_knife', name: 'Elmas Bıçak', tag: 'Alet', unique: true, quest: 'diamond_hunter',
      desc: 'Çalı ve lif otlarından her vuruşta +3 lif; en hızlı toplama.',
      needs: [['diamond', 2], ['gold_bar', 1], ['wood', 2]]
    },
    {
      id: 'diamond_spear', name: 'Elmas Mızrak', tag: 'Techizat', unique: true, quest: 'diamond_hunter',
      desc: 'Gölge Dişlerine 24 hasar verir ve gelen pençe hasarını 8 azaltır.',
      needs: [['diamond', 3], ['gold_bar', 2], ['wood', 6], ['fiber', 3]]
    }
  ];

  // Görev zinciri: her görev tarif(ler) açar; ilerleme sayacı questValue() ile okunur.
  const QUESTS = [
    { id: 'first_steps', title: 'İlk Adımlar', goal: '15 odun topla', counter: 'wood', target: 15, unlocks: ['stone_axe'], reward: [['fruit', 1]] },
    { id: 'solid_ground', title: 'Sağlam Zemin', goal: '15 taş topla', counter: 'stone', target: 15, unlocks: ['stone_pickaxe'] },
    { id: 'light_night', title: 'Işığı Yak', goal: 'Bir kamp ateşi kur', counter: 'campfire', target: 1, unlocks: ['torch'], reward: [['branch', 2]] },
    { id: 'craft_axe', title: 'İlk Alet', goal: 'Taş Balta üret', counter: 'axe', target: 1, unlocks: [], reward: [['stone', 2]] },
    { id: 'gatherer', title: 'Bilge Toplayıcı', goal: '12 lif topla', counter: 'fiber', target: 12, unlocks: ['stone_knife', 'bandage'] },
    { id: 'first_night', title: 'İlk Gece', goal: 'Geceyi atlat, 2. güne ulaş', counter: 'day', target: 2, unlocks: ['shelter'], reward: [['fruit', 2]] },
    { id: 'survive_night', title: 'İlk Geceden Sağ Çık', goal: 'Şafağı gör', counter: 'dawn', target: 1, unlocks: ['spike_trap', 'smoke_bomb'], reward: [['bandage', 1]] },
    { id: 'sweet_harvest', title: 'Tatlı Hasat', goal: '8 meyve topla', counter: 'fruit', target: 8, unlocks: ['fruit_puree', 'herbal_tea', 'salve'], reward: [['herbal_tea', 1]] },
    { id: 'warm_home', title: 'Sıcak Yuva', goal: 'Bir barınak kur', counter: 'shelter', target: 1, unlocks: ['bonfire'], reward: [['campfire', 1]] },
    { id: 'craftsman', title: 'Usta Eller', goal: '10 eşya üret', counter: 'crafted', target: 10, unlocks: ['lantern'], reward: [['fiber', 3]] },
    { id: 'explorer', title: 'Orman Kaşifi', goal: '5 farklı bölge keşfet', counter: 'region', target: 5, unlocks: ['spear'], reward: [['bandage', 2]] },
    { id: 'repel_shadow', title: 'Gölge Dişi Uzaklaştır', goal: 'Bir Gölge Dişine vur', counter: 'repel', target: 1, unlocks: [], reward: [['fruit', 2]] },
    { id: 'fish_dinner', title: 'Balık Tut ve Pişir', goal: 'Bir balık pişir', counter: 'cooked_fish', target: 1, unlocks: [], reward: [['bandage', 1]] },
    // ---------- Uzatılmış ilerleme: balıkçılık, altın, elmas ve ustalık görevleri ----------
    { id: 'prospect', title: 'Altına Hücum', goal: '5 altın cevheri çıkar', counter: 'gold_ore', target: 5, unlocks: ['gold_pickaxe'], reward: [['wood', 4]] },
    { id: 'gold_rush', title: 'Külçe Dökümü', goal: '2 altın külçesi dök', counter: 'gold_bar', target: 2, unlocks: ['gold_axe', 'gold_knife'], reward: [['fiber', 4]] },
    { id: 'golden_edge', title: 'Altın Dokunuş', goal: '2 altın alet üret', counter: 'gold_tools', target: 2, unlocks: ['gold_lantern', 'diamond_pickaxe'], reward: [['gold_bar', 1]] },
    { id: 'diamond_hunter', title: 'Elmas Avcısı', goal: '6 elmas çıkar', counter: 'diamond', target: 6, unlocks: ['diamond_axe', 'diamond_knife', 'diamond_spear'], reward: [['salve', 1]] },
    { id: 'diamond_forge', title: 'Elmas Ustası', goal: '2 elmas alet üret', counter: 'diamond_tools', target: 2, unlocks: [], reward: [['gold_bar', 2]] },
    { id: 'master_crafter', title: 'Ormanın Zanaatkârı', goal: '25 eşya üret', counter: 'crafted', target: 25, unlocks: [], reward: [['salve', 1], ['herbal_tea', 1]] },
    { id: 'night_watch', title: 'Gece Nöbeti', goal: '5 Gölge Dişi püskürt', counter: 'repel', target: 5, unlocks: [], reward: [['bandage', 2]] },
    { id: 'trailblazer', title: 'Orman Gezgini', goal: '7 farklı bölge keşfet', counter: 'region', target: 7, unlocks: [], reward: [['herbal_tea', 2]] },
    { id: 'angler', title: 'Gölün Hediyesi', goal: '3 balık pişir', counter: 'cooked_fish', target: 3, unlocks: [], reward: [['bandage', 2]] }
  ];
  // Kaynak toplandığında hangi görev sayacına yazılacağı (altın cevheri ve elmas da sayılır)
  const QUEST_COUNTERS = { wood: 'wood', stone: 'stone', fiber: 'fiber', fruit: 'fruit', gold_ore: 'gold_ore', diamond: 'diamond' };
  // Altın / elmas alet kimlikleri: üretimde ilgili görev sayacını artırmak ve envanterden tamamlamak için ortak listeler
  const GOLD_TOOL_IDS = ['gold_axe', 'gold_pickaxe', 'gold_knife'];
  const DIAMOND_TOOL_IDS = ['diamond_axe', 'diamond_pickaxe', 'diamond_knife', 'diamond_spear'];
  // Alet kademeleri: 1 taş, 2 altın, 3 elmas — kazandırılan ek kaynak ve vuruş aralığı (saniye)
  const TOOL_TIER_BONUS = { 1: 1, 2: 2, 3: 3 };
  const TOOL_TIER_SPEED = { 1: 0.26, 2: 0.215, 3: 0.175 };
  const TOOL_TIER_SPEED_LABELS = { 1: 'Hızlı', 2: 'Çok hızlı', 3: 'Şimşek gibi' };

  // Doğal kaynak düğümlerinin özellikleri
  const NODE_INFO = {
    oak:   { label: 'Meşe Ağacı', action: 'Odun Topla', maxHp: 3, respawn: [95, 140], solidR: 5.2, promptY: 52, depleted: 'stump', resource: 'wood' },
    pine:  { label: 'Çam Ağacı', action: 'Odun Topla', maxHp: 3, respawn: [95, 145], solidR: 4.6, promptY: 58, depleted: 'stump', resource: 'wood' },
    birch: { label: 'Huş Ağacı', action: 'Odun Topla', maxHp: 2, respawn: [85, 120], solidR: 4.0, promptY: 48, depleted: 'stump', resource: 'wood' },
    bush:  { label: 'Yaban Çalısı', action: 'Meyve ve Lif Topla', maxHp: 2, respawn: [65, 95], solidR: 0, promptY: 24, depleted: 'bush_bare', resource: 'fruit' },
    fiber: { label: 'Lif Otu', action: 'Lif Topla', maxHp: 2, respawn: [55, 85], solidR: 0, promptY: 22, depleted: null, resource: 'fiber' },
    rock:  { label: 'Kaya', action: 'Taş Kır', maxHp: 3, respawn: [115, 165], solidR: 7.2, promptY: 24, depleted: 'pebbles', resource: 'stone' },
    branch:{ label: 'Kuru Dal', action: 'Dal Topla', maxHp: 1, respawn: [45, 75], solidR: 0, promptY: 12, depleted: null, resource: 'branch' },
    log:   { label: 'Devrik Kütük', action: 'Kütüğü Parçala', maxHp: 1, respawn: [100, 150], solidR: 0, promptY: 20, depleted: null, resource: 'wood' },
    // Yeni maden damarları: pick = gereken en düşük kazma seviyesi (1 taş, 2 altın, 3 elmas)
    gold_rock:    { label: 'Altın Damarı', action: 'Altın Cevheri Kaz', maxHp: 5, respawn: [240, 340], solidR: 7.2, promptY: 24, depleted: 'pebbles', resource: 'gold_ore', pick: 1 },
    diamond_rock: { label: 'Elmas Damarı', action: 'Elmas Kaz', maxHp: 5, respawn: [340, 480], solidR: 7.2, promptY: 24, depleted: 'pebbles', resource: 'diamond', pick: 2 }
  };

  // Dekoratif nesnelerin çarpışma kutuları (dünya pikseli, nesne tabanına göre)
  const DECOR_COLLIDERS = {
    cabin: { type: 'rect', ox: -33, oy: -58, w: 66, h: 50 },
    chest: { type: 'circle', ox: 0, oy: -9, r: 9 },
    barrel: { type: 'circle', ox: 0, oy: -7, r: 6.5 },
    crate: { type: 'rect', ox: -8, oy: -18, w: 16, h: 16 },
    bench: { type: 'rect', ox: -15, oy: -10, w: 30, h: 9 },
    fence_h: { type: 'rect', ox: -15, oy: -10, w: 30, h: 8 },
    fence_v: { type: 'rect', ox: -4, oy: -20, w: 8, h: 20 },
    garden: { type: 'rect', ox: -17, oy: -20, w: 34, h: 18 },
    stone_stand: { type: 'circle', ox: 0, oy: -8, r: 8 },
    ancient_tree: { type: 'circle', ox: 0, oy: -8, r: 11 }
  };

  const CAMPFIRE_MAX_FUEL = 420;
  const CAMPFIRE_START_FUEL = 360;
  const STARTER_FUEL = 250;
  // Şenlik ateşi: daha büyük güvenli çember, daha güçlü ışık ve daha fazla yakıt
  const BONFIRE_MAX_FUEL = 620;
  const BONFIRE_START_FUEL = 540;
  const BONFIRE_SAFE_RADIUS = 190;
  const BONFIRE_LIGHT_RADIUS = 182;
  /** Yakıt azaldıkça ateşin ışık ve güvenli alan yarıçapı küçülür (en az %45). */
  function fireRadiusFactor(s) {
    if (!s || !s.lit || s.fuel <= 0) return 0;
    return 0.45 + 0.55 * clampNum(s.fuel / fireMaxFuel(s), 0, 1);
  }
  function fireSafeRadius(s) { return (s && s.big ? BONFIRE_SAFE_RADIUS : CAMPFIRE_SAFE_RADIUS) * fireRadiusFactor(s); }
  function fireLightRadius(s) { return (s && s.big ? BONFIRE_LIGHT_RADIUS : CAMPFIRE_LIGHT_RADIUS) * fireRadiusFactor(s); }
  function fireMaxFuel(s) { return s && s.big ? BONFIRE_MAX_FUEL : CAMPFIRE_MAX_FUEL; }

  // ======================================================================
  // 2) SES MOTORU — Harici dosya kullanmadan WebAudio ile prosedürel sesler
  // ======================================================================
  const Sound = {
    ctx: null, master: null, musicBus: null, sfxBus: null, noiseBuf: null,
    musicVol: 35, sfxVol: 70, unlocked: false,
    nextNote: 0, step: 0, fireTimer: 0, lastMode: 'day',

    init() {
      if (this.ctx) return;
      const AC = window.AudioContext || window.webkitAudioContext;
      if (!AC) return;
      try {
        this.ctx = new AC();
        this.master = this.ctx.createGain();
        this.master.gain.value = 0.9;
        this.master.connect(this.ctx.destination);
        this.musicBus = this.ctx.createGain();
        this.musicBus.connect(this.master);
        this.sfxBus = this.ctx.createGain();
        this.sfxBus.connect(this.master);
        // Kısa beyaz gürültü tamponu (vuruş, ateş, yeme sesleri için)
        const len = Math.floor(this.ctx.sampleRate * 0.7);
        const buf = this.ctx.createBuffer(1, len, this.ctx.sampleRate);
        const data = buf.getChannelData(0);
        for (let i = 0; i < len; i++) data[i] = Math.random() * 2 - 1;
        this.noiseBuf = buf;
        this.nextNote = this.ctx.currentTime + 0.4;
        this.applyVolumes();
      } catch (e) { this.ctx = null; }
    },
    unlock() {
      this.init();
      if (!this.ctx) return;
      if (this.ctx.state === 'suspended') this.ctx.resume().catch(() => {});
      this.unlocked = true;
    },
    applyVolumes() {
      if (!this.ctx) return;
      const t = this.ctx.currentTime;
      this.musicBus.gain.setTargetAtTime((this.musicVol / 100) * 0.42, t, 0.08);
      this.sfxBus.gain.setTargetAtTime((this.sfxVol / 100) * 0.82, t, 0.05);
    },
    setVolumes(music, sfx) { this.musicVol = music; this.sfxVol = sfx; this.applyVolumes(); },

    // Tek osilatörlü yumuşak nota
    tone(freq, dur, type = 'sine', vol = 0.2, opts = {}) {
      if (!this.ctx) return;
      const t0 = this.ctx.currentTime + (opts.delay || 0);
      const osc = this.ctx.createOscillator();
      const g = this.ctx.createGain();
      osc.type = type;
      osc.frequency.setValueAtTime(Math.max(20, freq), t0);
      if (opts.to) osc.frequency.exponentialRampToValueAtTime(Math.max(20, opts.to), t0 + dur);
      g.gain.setValueAtTime(0.0001, t0);
      g.gain.exponentialRampToValueAtTime(Math.max(0.0002, vol), t0 + (opts.attack || 0.012));
      g.gain.exponentialRampToValueAtTime(0.0001, t0 + dur);
      osc.connect(g); g.connect(opts.bus || this.sfxBus);
      osc.start(t0); osc.stop(t0 + dur + 0.03);
    },
    // Filtreli gürültü patlaması
    noise(dur, vol = 0.2, freq = 900, delay = 0, q = 0.8) {
      if (!this.ctx || !this.noiseBuf) return;
      const t0 = this.ctx.currentTime + delay;
      const src = this.ctx.createBufferSource(); src.buffer = this.noiseBuf;
      const f = this.ctx.createBiquadFilter(); f.type = 'bandpass'; f.frequency.value = freq; f.Q.value = q;
      const g = this.ctx.createGain();
      g.gain.setValueAtTime(vol, t0);
      g.gain.exponentialRampToValueAtTime(0.0001, t0 + dur);
      src.connect(f); f.connect(g); g.connect(this.sfxBus);
      src.start(t0); src.stop(t0 + dur + 0.02);
    },

    play(name) {
      if (!this.ctx || this.sfxVol <= 0) return;
      switch (name) {
        case 'ui': this.tone(520, 0.06, 'square', 0.06, { to: 660 }); break;
        case 'pickup': this.tone(620, 0.09, 'triangle', 0.15, { to: 880 }); this.tone(930, 0.12, 'triangle', 0.1, { delay: 0.06 }); break;
        case 'chop': this.noise(0.11, 0.3, 520, 0, 1.3); this.tone(150, 0.12, 'square', 0.16, { to: 70 }); break;
        case 'mine': this.noise(0.08, 0.26, 1700, 0, 1.8); this.tone(240, 0.13, 'triangle', 0.18, { to: 110 }); this.tone(1450, 0.09, 'square', 0.05, { delay: 0.01 }); break;
        case 'rustle': this.noise(0.15, 0.18, 1250, 0, 0.7); break;
        case 'swing': this.noise(0.09, 0.14, 900, 0, 0.9); this.tone(320, 0.08, 'triangle', 0.06, { to: 180 }); break;
        case 'fish': this.noise(0.18, 0.2, 1600, 0, 0.6); this.tone(520, 0.14, 'sine', 0.08, { to: 780 }); break;
        case 'rain': this.noise(0.5, 0.05, 2600, 0, 0.4); break;
        case 'craft': [523, 659, 784, 1046].forEach((f, i) => this.tone(f, 0.22, 'triangle', 0.14, { delay: i * 0.075 })); break;
        case 'eat': this.noise(0.1, 0.2, 700, 0, 1.2); this.noise(0.09, 0.16, 520, 0.13, 1.2); this.tone(400, 0.08, 'sine', 0.1, { delay: 0.22, to: 560 }); break;
        case 'place': this.tone(150, 0.18, 'square', 0.16, { to: 80 }); this.noise(0.12, 0.14, 380, 0.02, 0.8); break;
        case 'light': this.noise(0.25, 0.17, 1400, 0, 0.5); this.tone(330, 0.22, 'sine', 0.09, { to: 520 }); break;
        case 'deny': this.tone(190, 0.13, 'square', 0.08, { to: 140 }); break;
        case 'hit': this.noise(0.2, 0.36, 320, 0, 0.7); this.tone(170, 0.24, 'sawtooth', 0.2, { to: 55 }); break;
        case 'hurt': this.tone(230, 0.18, 'sawtooth', 0.15, { to: 90 }); this.noise(0.12, 0.2, 500, 0, 0.8); break;
        case 'growl': this.tone(95, 0.45, 'sawtooth', 0.11, { to: 62 }); this.tone(140, 0.35, 'square', 0.035, { to: 80, delay: 0.05 }); break;
        case 'howl': this.tone(260, 0.9, 'sawtooth', 0.07, { to: 180 }); this.tone(390, 0.75, 'sine', 0.05, { to: 260, delay: 0.12 }); break;
        case 'nightfall': this.tone(330, 0.7, 'sine', 0.11, { to: 165 }); this.tone(247, 0.9, 'triangle', 0.08, { to: 123, delay: 0.18 }); break;
        case 'dawn': [392, 494, 587, 784].forEach((f, i) => this.tone(f, 0.7, 'sine', 0.09, { delay: i * 0.13 })); break;
        case 'save': this.tone(660, 0.07, 'square', 0.05); this.tone(880, 0.1, 'square', 0.05, { delay: 0.08 }); break;
        case 'task': [523, 659, 784, 1046].forEach((f, i) => this.tone(f, 0.3, 'triangle', 0.12, { delay: i * 0.09 })); break;
        case 'death': [220, 185, 147, 110].forEach((f, i) => this.tone(f, 0.55, 'sawtooth', 0.1, { delay: i * 0.18, to: f * 0.7 })); break;
        default: break;
      }
    },

    // Ambiyans müziği: gündüz neşeli pentatonik, gece daha yavaş ve minör
    updateMusic(mode, darkness, dt) {
      if (!this.ctx || this.ctx.state !== 'running') return;
      const now = this.ctx.currentTime;
      if (this.nextNote < now) this.nextNote = now + 0.15;
      const night = darkness > 0.55 || mode === 'gameover';
      if (this.lastMode !== (night ? 'night' : 'day')) { this.lastMode = night ? 'night' : 'day'; this.step = 0; }
      const daySeq = [293.66, 392.0, 440.0, 523.25, 587.33, 659.25, 587.33, 440.0, 392.0, 329.63, 392.0, 523.25, 659.25, 783.99, 659.25, 440.0];
      const nightSeq = [220.0, 261.63, 329.63, 392.0, 329.63, 261.63, 246.94, 293.66, 220.0, 0, 196.0, 261.63, 329.63, 0, 293.66, 246.94];
      const seq = night ? nightSeq : daySeq;
      const beat = night ? 0.72 : 0.52;
      let guard = 0;
      while (this.nextNote < now + 0.25 && guard++ < 4) {
        const t = this.nextNote;
        const f = seq[this.step % seq.length];
        if (f > 0 && this.musicVol > 0) {
          const delay = Math.max(0, t - now);
          this.tone(f, beat * 1.25, night ? 'sine' : 'triangle', night ? 0.09 : 0.075, { delay, bus: this.musicBus, attack: 0.05 });
          if (!night && this.step % 4 === 0) this.tone(f / 2, beat * 1.8, 'sine', 0.055, { delay, bus: this.musicBus, attack: 0.08 });
          if (night && this.step % 8 === 0) this.tone(f / 2, beat * 3.2, 'sine', 0.06, { delay, bus: this.musicBus, attack: 0.25 });
        }
        this.step++;
        this.nextNote += beat;
      }
    }
  };

  // ======================================================================
  // 3) PIXEL İKONLAR VE PROSEDÜREL SPRITE ÜRETİMİ
  // ======================================================================
  /** Yeni bir offscreen canvas oluşturup çizim fonksiyonunu çalıştırır. */
  function createCanvas(w, h, draw) {
    const c = document.createElement('canvas');
    c.width = w; c.height = h;
    const g = c.getContext('2d');
    g.imageSmoothingEnabled = false;
    if (draw) draw(g, c);
    return c;
  }
  /** Piksel dikdörtgeni (tam sayıya yuvarlar). */
  function px(g, x, y, w = 1, h = 1, color = '#fff') {
    g.fillStyle = color; g.fillRect(Math.round(x), Math.round(y), Math.round(w), Math.round(h));
  }
  /** İki nokta arasına kalınlıklı piksel çizgisi çizer (Bresenham). */
  function pxLine(g, x0, y0, x1, y1, color, thick = 1) {
    x0 = Math.round(x0); y0 = Math.round(y0); x1 = Math.round(x1); y1 = Math.round(y1);
    const dx = Math.abs(x1 - x0), dy = Math.abs(y1 - y0);
    const sx = x0 < x1 ? 1 : -1, sy = y0 < y1 ? 1 : -1;
    let err = dx - dy, guard = 0;
    g.fillStyle = color;
    while (guard++ < 600) {
      g.fillRect(x0 - (thick >> 1), y0 - (thick >> 1), thick, thick);
      if (x0 === x1 && y0 === y1) break;
      const e2 = err * 2;
      if (e2 > -dy) { err -= dy; x0 += sx; }
      if (e2 < dx) { err += dx; y0 += sy; }
    }
  }
  /** ASCII piksel haritasını palete göre tuvale basar. */
  function blitMap(g, rows, palette, ox = 0, oy = 0, scale = 1) {
    for (let y = 0; y < rows.length; y++) {
      const row = rows[y];
      for (let x = 0; x < row.length; x++) {
        const ch = row[x];
        if (ch === '.' || ch === ' ') continue;
        const col = palette[ch];
        if (col) { g.fillStyle = col; g.fillRect(ox + x * scale, oy + y * scale, scale, scale); }
      }
    }
  }

  // ---------- 8x8 piksel arayüz ikonları ----------
  const UI_ICON_DEFS = {
    heart: { pal: { r: '#f04b48', R: '#ffc0a6' }, rows: [
      '........', '.rr..rr.', 'rRRrrrrr', 'rRrrrrrr', '.rrrrrr.', '..rrrr..', '...rr...', '........'] },
    food: { pal: { o: '#4b2a12', m: '#d9893e', M: '#ffd392', d: '#a65f25', w: '#f2e7d0' }, rows: [
      '...oooo.', '..oMMmoo', '.oMmmmmo', '.oMmmddo', '..omddo.', '..oowo..', '.owwo...', '..oo....'] },
    energy: { pal: { b: '#42b7ea', B: '#d7f6ff' }, rows: [
      '.....bb.', '....bbB.', '...bbB..', '..bbbb..', '...bbB..', '..bbB...', '.bbB....', '.bb.....'] },
    play: { pal: { p: '#fff4d2' }, rows: [
      '........', '.pp.....', '.pppp...', '.ppppp..', '.ppppp..', '.pppp...', '.pp.....', '........'] },
    continue: { pal: { p: '#b3e485', d: '#5d8d4e' }, rows: [
      '....pppp', '....pppp', '....pp..', '....pp..', 'pppppp..', 'pppppp..', '....pp..', '....pp..'] },
    gear: { pal: { g: '#e4d9b4', k: '#27352b' }, rows: [
      '..g..g..', '.gggggg.', '.gg..gg.', 'ggg..ggg', 'ggg..ggg', '.gg..gg.', '.gggggg.', '..g..g..'] },
    leaf: { pal: { g: '#69a850', G: '#b8e37b' }, rows: [
      '......gg', '....ggGg', '...ggGgg', '..ggGgg.', '.ggGgg..', '.gGgg...', '.ggg....', '..g.....'] },
    save: { pal: { w: '#d9d2c0', b: '#3a4a40' }, rows: [
      'wwwwwwww', 'wbbbbbww', 'wbwwwbww', 'wbwwwbww', 'wwwwwwww', 'wbbbbwww', 'wbbbbwww', 'wwwwwwww'] },
    close: { pal: { p: '#f0e8d2' }, rows: [
      'pp....pp', '.pp..pp.', '..pppp..', '...pp...', '...pp...', '..pppp..', '.pp..pp.', 'pp....pp'] },
    home: { pal: { r: '#e0914a', R: '#ffc06e', w: '#d9cfb5', k: '#3a2a1f', d: '#4a3323' }, rows: [
      '...rr...', '..rRrr..', '.rRrrrr.', 'rRrrrrrr', 'dddddddd', '.wwwwww.', '.wwkkww.', '.wwwwww.'] },
    refresh: { pal: { p: '#e8ddc0' }, rows: [
      '..pppp..', '.pp..ppp', 'pp....pp', 'pp......', 'pp......', 'pp....pp', '.pp..pp.', '..pppp..'] },
    note: { pal: { p: '#f3cf6c' }, rows: [
      '....pppp', '....pppp', '....p..p', '....p..p', '....p..p', '.pppp.pp', 'ppppp.pp', '.ppp..pp'] },
    sound: { pal: { p: '#d7e8c2' }, rows: [
      '...p....', '..pp..p.', 'pppp...p', 'pppp.p.p', 'pppp.p.p', 'pppp...p', '..pp..p.', '...p....'] },
    shake: { pal: { p: '#e7d5ae' }, rows: [
      '........', '..pppp..', '.p....p.', 'pp.pp.pp', 'pp.pp.pp', '.p....p.', '..pppp..', '........'] },
    map: { pal: { p: '#cfe3ba', d: '#8cab82' }, rows: [
      '........', '.pp.pp.p', 'pppppppp', 'pdppdppd', 'pppppppp', '.pp.pp.p', 'pppppppp', '........'] },
    expand: { pal: { p: '#e9dfc4' }, rows: [
      'pp....pp', 'pp....pp', '........', '...pp...', '...pp...', '........', 'pp....pp', 'pp....pp'] },
    skull: { pal: { w: '#f1e8d9', k: '#2a1a19' }, rows: [
      '..wwww..', '.wwwwww.', 'wwwwwwww', 'wkkwwkkw', 'wkkwwkkw', '.wwwwww.', '..wkkw..', '..wwww..'] },
    warning: { pal: { y: '#f5c24d', k: '#3a250a' }, rows: [
      '...yy...', '..yyyy..', '..yyyy..', '.yykkyy.', '.yykkyy.', '.yyyyyy.', 'yyyyyyyy', 'yyyyyyyy'] },
    lock: { pal: { y: '#e8c46a', k: '#3a2c12' }, rows: [
      '..yyyy..', '.yy..yy.', '.yy..yy.', 'yyyyyyyy', 'yyyyyyyy', 'yyykkyyy', 'yyykkyyy', 'yyyyyyyy'] },
    eye: { pal: { e: '#8f2929', E: '#ff6c59', k: '#1a0c0c' }, rows: [
      '........', '..eeee..', '.eEEEEe.', 'eEEkkEEe', 'eEEkkEEe', '.eEEEEe.', '..eeee..', '........'] },
    rain: { pal: { b: '#7fb6d9', B: '#cfe6f2' }, rows: [
      '..bb.bb.', '.bb.bb..', 'bb..bb.b', '..bb.bb.', '.bb.bb..', 'bb..bb.b', '..bb.bb.', '.bb.bb..'] },
    moon: { pal: { b: '#cfe2ff', B: '#ffffff' }, rows: [
      '..bbbb..', '.bbbb...', '.bbb....', 'bbb.....', 'bbb.....', '.bbb....', '.bbbb..B', '..bbbb..'] },
    sun: { pal: { y: '#ffcb4a', Y: '#fff2a6' }, rows: [
      '...yy...', '.y.yy.y.', '..yyyy..', 'yyyYYyyy', 'yyyYYyyy', '..yyyy..', '.y.yy.y.', '...yy...'] }
  };
  const ICON_CACHE = new Map(); // ad -> 16x16 canvas

  /** 8x8 arayüz ikonunu 16x16 tuvale büyütür. */
  function buildUIIcon(name) {
    const def = UI_ICON_DEFS[name];
    if (!def) return null;
    return createCanvas(16, 16, (g) => blitMap(g, def.rows, def.pal, 0, 0, 2));
  }

  // ---------- 16x16 eşya ikonları ----------
  const ITEM_MAPS = {
    wood: { pal: { o: '#1b130d', w: '#7a4b27', W: '#a86f3c', l: '#d39a5e', d: '#4b2c17' }, rows: [
      '................', '................', '................', '....oooooooo....', '..ooWWWWWWWWoo..',
      '.oWllllllllllWo.', '.oWllWWWWWWllWo.', '.oWllWddddWllWo.', '.oWllWdwwdWllWo.', '.oWllWddddWllWo.',
      '.oWllWWWWWWllWo.', '.oWllllllllllWo.', '..ooWWWWWWWWoo..', '....oooooooo....', '................', '................'] },
    stone: { pal: { o: '#1a1d22', s: '#3f4851', g: '#5a6570', G: '#7a8791', h: '#a2adb4' }, rows: [
      '................', '................', '.....oooooo.....', '...oGGGGGGGGo...', '..oGGGhhhGGGso..',
      '.oGGGhhhGGGGsso.', '.oGGhhhGGGGGgso.', '.oGGGGGGGGGGgso.', '.oGGGGGGGGGgsso.', '..oGGGGGGGgsso..',
      '..oGGGGGGgssso..', '...ogggssssoo...', '....oooooooo....', '................', '................', '................'] },
    fruit: { pal: { o: '#2a120c', r: '#d9413a', R: '#ff7b62', d: '#9f2528', s: '#6b4224', G: '#5f9f49', g: '#9bd36a' }, rows: [
      '................', '................', '.......oo.ooo...', '......oso.oGgo..', '....oorrrroo....',
      '...orRRrrrrro...', '..orRRrrrrrrdo..', '..orRrrrrrrrdo..', '..orrrrrrrrrdo..', '..orrrrrrrrddo..',
      '...orrrrrrddo...', '....oorrddoo....', '.....oooooo.....', '................', '................', '................'] }
  };

  /** Alev ikonu çizer (meşale ve kamp ateşi ikonlarında kullanılır). */
  function drawFlameIcon(g, cx, baseY, h, w) {
    const layers = [
      { h: h, w: w, c: '#dd4f22' },
      { h: h * 0.74, w: w * 0.68, c: '#ff922e' },
      { h: h * 0.46, w: w * 0.4, c: '#ffe36e' }
    ];
    for (const L of layers) {
      for (let y = 0; y < L.h; y++) {
        const t = y / L.h; // 0 taban, 1 uç
        const half = L.w * Math.pow(1 - t, 0.72) * (0.62 + 0.38 * Math.min(1, (t + 0.18) * 1.6));
        const sway = Math.sin(t * 3.1 + L.h) * (L.w * 0.22) * t;
        const x = Math.round(cx + sway - half);
        px(g, x, Math.round(baseY - L.h + y), Math.max(1, Math.round(half * 2)), 1, L.c);
      }
    }
  }

  // ---------- Alet ikonları: taş / altın / elmas kademeleri aynı geometriyi farklı paletle kullanır ----------
  const TOOL_ICON_PALS = {
    1: { blade: '#aab4ba', shade: '#7f8a92', hi: '#d8dedc', edge: '#eef3f1', handle: '#8a5a32', grip: '#c08a54' },
    2: { blade: '#ffd24a', shade: '#c9932b', hi: '#fff2a8', edge: '#fffbe0', handle: '#7a4a24', grip: '#d9a441' },
    3: { blade: '#8fe9ff', shade: '#3fa7c4', hi: '#e8fdff', edge: '#ffffff', handle: '#5b3a22', grip: '#c9b98f' }
  };
  function drawAxeIcon(g, pal) {
    const O = '#1b130d';
    pxLine(g, 3, 14, 10, 6, O, 4); pxLine(g, 3, 14, 10, 6, pal.handle, 2); pxLine(g, 4, 13, 9, 7, pal.grip, 1);
    px(g, 8, 1, 6, 2, O); px(g, 12, 2, 2, 6, O); px(g, 7, 3, 3, 4, O); px(g, 9, 5, 3, 2, O);
    px(g, 9, 2, 3, 1, pal.blade); px(g, 12, 3, 1, 4, pal.shade); px(g, 8, 4, 3, 2, pal.blade);
    px(g, 9, 4, 2, 1, pal.hi); px(g, 8, 4, 1, 2, pal.edge); px(g, 12, 2, 1, 2, pal.edge);
    // Kademe bileziği (sap ile baş birleşimi)
    px(g, 8, 7, 3, 1, pal.shade);
  }
  function drawPickaxeIcon(g, pal) {
    const O = '#1b130d';
    pxLine(g, 3, 14, 10, 6, O, 4); pxLine(g, 3, 14, 10, 6, pal.handle, 2); pxLine(g, 4, 13, 9, 7, pal.grip, 1);
    const arc = [[4, 6], [6, 4], [9, 2], [12, 3], [14, 6]];
    for (let i = 0; i < arc.length - 1; i++) pxLine(g, arc[i][0], arc[i][1], arc[i + 1][0], arc[i + 1][1], O, 5);
    for (let i = 0; i < arc.length - 1; i++) pxLine(g, arc[i][0], arc[i][1], arc[i + 1][0], arc[i + 1][1], pal.blade, 3);
    pxLine(g, 7, 4, 9, 3, pal.hi, 1); pxLine(g, 10, 3, 12, 4, pal.hi, 1);
    px(g, 4, 5, 2, 2, pal.shade); px(g, 13, 5, 1, 2, pal.shade);
    px(g, 8, 6, 3, 1, pal.shade);
  }
  function drawKnifeIcon(g, pal) {
    const O = '#1b130d';
    pxLine(g, 3, 14, 8, 9, O, 4); pxLine(g, 3, 14, 8, 9, pal.handle, 2); pxLine(g, 4, 13, 7, 9, pal.grip, 1);
    px(g, 7, 3, 3, 7, O); px(g, 9, 4, 2, 6, O); px(g, 11, 6, 2, 4, O);
    px(g, 8, 4, 2, 5, pal.blade); px(g, 10, 6, 1, 3, pal.shade); px(g, 8, 4, 1, 2, pal.hi); px(g, 10, 4, 1, 2, pal.edge);
    px(g, 7, 9, 4, 1, pal.shade);
  }

  /** Eşya ikonunu 16x16 tuvale çizer. */
  function drawItemIcon(g, id) {
    if (ITEM_MAPS[id]) { const d = ITEM_MAPS[id]; blitMap(g, d.rows, d.pal); return; }
    const O = '#1b130d';
    // Kısa yardımcı: bu ikon çizimlerinde hedef tuval her zaman g'dir.
    const ip = (x, y, w, h, c) => px(g, x, y, w, h, c);
    switch (id) {
      case 'branch': {
        pxLine(g, 2, 13, 10, 5, O, 5); pxLine(g, 2, 13, 10, 5, '#7c4e2a', 3); pxLine(g, 3, 12, 9, 6, '#b17c49', 1);
        pxLine(g, 9, 6, 13, 3, O, 3); pxLine(g, 9, 6, 13, 3, '#956438', 1);
        pxLine(g, 8, 8, 12, 11, O, 3); pxLine(g, 8, 8, 12, 11, '#7c4e2a', 1);
        pxLine(g, 11, 2, 14, 4, '#4c803d', 3); pxLine(g, 12, 2, 14, 3, '#9bd36a', 1);
        pxLine(g, 13, 10, 14, 12, '#4c803d', 2);
        break;
      }
      case 'fiber': {
        // Sap demeti: altta bağlı, üstte başaklar
        const stalks = [[4, 13, 3, 4], [6, 14, 6, 2], [8, 14, 8, 3], [10, 13, 11, 2], [12, 12, 13, 5]];
        for (const s of stalks) { pxLine(g, s[0], s[1], s[2], s[3], O, 3); pxLine(g, s[0], s[1], s[2], s[3], '#cfb073', 1); }
        pxLine(g, 5, 13, 8, 6, '#4d833e', 2); pxLine(g, 10, 13, 8, 5, '#6aa74e', 2);
        pxLine(g, 7, 12, 11, 7, '#4d833e', 1);
        ip(3, 2, 2, 4, O); ip(3, 2, 1, 3, '#f0d792'); ip(11, 1, 2, 4, O); ip(11, 1, 1, 3, '#f0d792');
        ip(6, 1, 2, 2, '#e7c883'); ip(7, 2, 2, 2, '#f0d792');
        // Bağ ipi
        ip(4, 11, 8, 4, O); ip(5, 12, 6, 2, '#8c5a2e'); ip(6, 12, 1, 2, '#c58d4f'); ip(9, 12, 1, 2, '#c58d4f');
        break;
      }
      case 'stone_axe': drawAxeIcon(g, TOOL_ICON_PALS[1]); break;
      case 'gold_axe': drawAxeIcon(g, TOOL_ICON_PALS[2]); break;
      case 'diamond_axe': drawAxeIcon(g, TOOL_ICON_PALS[3]); break;
      case 'stone_pickaxe': drawPickaxeIcon(g, TOOL_ICON_PALS[1]); break;
      case 'gold_pickaxe': drawPickaxeIcon(g, TOOL_ICON_PALS[2]); break;
      case 'diamond_pickaxe': drawPickaxeIcon(g, TOOL_ICON_PALS[3]); break;
      case 'campfire': {
        // Çapraz odunlar
        pxLine(g, 3, 14, 12, 10, O, 4); pxLine(g, 3, 14, 12, 10, '#7c4d29', 2);
        pxLine(g, 13, 14, 4, 10, O, 4); pxLine(g, 13, 14, 4, 10, '#9a6437', 2);
        pxLine(g, 4, 13, 11, 10, '#c08a54', 1);
        // Taş çember
        ip(1, 12, 3, 2, O); ip(1, 12, 2, 1, '#7a858d'); ip(12, 12, 3, 2, O); ip(13, 12, 2, 1, '#7a858d');
        drawFlameIcon(g, 8, 11, 10, 4.6);
        ip(7, 8, 2, 2, '#fff0a0');
        break;
      }
      case 'torch': {
        ip(6, 8, 4, 7, O); ip(7, 8, 2, 6, '#8a5a32'); ip(7, 8, 1, 6, '#c08a54');
        ip(5, 7, 6, 3, O); ip(6, 8, 4, 1, '#5f3d21');
        drawFlameIcon(g, 8, 7, 7, 3.6);
        ip(7, 4, 2, 2, '#fff1a6');
        break;
      }
      case 'stone_knife': drawKnifeIcon(g, TOOL_ICON_PALS[1]); break;
      case 'gold_knife': drawKnifeIcon(g, TOOL_ICON_PALS[2]); break;
      case 'diamond_knife': drawKnifeIcon(g, TOOL_ICON_PALS[3]); break;
      case 'bandage': {
        // Sarılı rulo
        ip(3, 8, 10, 6, O); ip(4, 9, 8, 4, '#efe6d2'); ip(4, 9, 8, 1, '#fffaf0'); ip(4, 12, 8, 1, '#c9bda6');
        ip(9, 6, 4, 3, O); ip(10, 6, 3, 2, '#efe6d2');
        // Kırmızı artı
        ip(7, 2, 3, 7, '#b4433a'); ip(5, 4, 7, 3, '#b4433a'); ip(6, 3, 5, 5, '#d95c4c');
        break;
      }
      case 'fruit_puree': {
        // Kase
        ip(2, 8, 12, 2, O); ip(3, 10, 10, 4, O); ip(4, 10, 8, 3, '#c9a26b'); ip(4, 10, 8, 1, '#e8c78f');
        // Püre
        ip(4, 7, 8, 3, O); ip(5, 7, 6, 2, '#e0574f'); ip(5, 7, 3, 1, '#ff8a7a');
        // Kaşık
        pxLine(g, 11, 6, 13, 2, O, 3); pxLine(g, 11, 6, 13, 2, '#d9cfb5', 1); ip(12, 1, 3, 3, '#d9cfb5');
        break;
      }
      case 'herbal_tea': {
        // Fincan ve kulplar
        ip(3, 7, 9, 2, O); ip(3, 9, 9, 5, O); ip(4, 9, 7, 4, '#e8ddc8'); ip(4, 9, 7, 1, '#fff6e4');
        ip(2, 9, 2, 3, O); ip(1, 10, 2, 2, '#e8ddc8'); ip(11, 9, 2, 3, O); ip(13, 10, 1, 2, '#e8ddc8');
        // Sıvı ve buhar
        ip(4, 8, 7, 2, '#6a9a4e'); ip(5, 8, 5, 1, '#9bd36a');
        ip(6, 3, 1, 3, '#cfe3c0'); ip(6, 2, 2, 1, '#cfe3c0'); ip(9, 4, 1, 2, '#cfe3c0');
        // Yaprak
        ip(10, 4, 3, 2, '#5f9f49');
        break;
      }
      case 'bonfire': {
        // Büyük çapraz odunlar ve taş çember
        pxLine(g, 1, 15, 14, 10, O, 5); pxLine(g, 1, 15, 14, 10, '#7c4d29', 3);
        pxLine(g, 14, 15, 2, 10, O, 5); pxLine(g, 14, 15, 2, 10, '#9a6437', 3);
        ip(1, 12, 3, 2, O); ip(1, 12, 2, 1, '#7a858d'); ip(12, 12, 3, 2, O); ip(13, 12, 2, 1, '#7a858d');
        drawFlameIcon(g, 8, 12, 12, 5.6);
        ip(7, 8, 2, 2, '#fff0a0');
        break;
      }
      case 'lantern': {
        // Tutamak
        ip(6, 1, 4, 2, O); ip(7, 2, 2, 2, '#8f9aa1');
        // Metal çerçeve
        ip(4, 4, 8, 2, O); ip(4, 12, 8, 2, O); ip(3, 5, 2, 8, O); ip(11, 5, 2, 8, O);
        ip(4, 5, 8, 7, '#3a2a1a');
        // Cam ve alev
        ip(5, 6, 6, 5, '#ffe9a8'); ip(6, 7, 4, 3, '#ffb347'); ip(7, 8, 2, 2, '#fff4c0');
        ip(5, 6, 1, 5, '#fff7d6');
        // Taban
        ip(4, 13, 8, 2, O); ip(5, 13, 6, 1, '#6b7378');
        break;
      }
      case 'spear': {
        // Uzun sap
        pxLine(g, 2, 15, 11, 6, O, 4); pxLine(g, 2, 15, 11, 6, '#8a5a32', 2); pxLine(g, 3, 14, 10, 6, '#c08a54', 1);
        // Taş uç ve bağ
        ip(9, 2, 3, 2, O); ip(11, 3, 2, 3, O); ip(12, 5, 2, 3, O);
        ip(10, 3, 2, 2, '#aab4ba'); ip(11, 4, 2, 2, '#8f9aa1'); ip(12, 6, 1, 2, '#d8dedc');
        ip(9, 6, 4, 1, '#d9b26a');
        break;
      }
      case 'wooden_spear': {
        // Uzun ahşap sap
        pxLine(g, 2, 15, 10, 6, O, 4); pxLine(g, 2, 15, 10, 6, '#8a5a32', 2); pxLine(g, 3, 14, 9, 6, '#c08a54', 1);
        // Sivriltilmiş ahşap uç
        ip(9, 2, 2, 5, O); ip(11, 4, 2, 3, O); ip(10, 3, 1, 3, '#d9a86a'); ip(11, 5, 1, 1, '#f0c98a');
        ip(8, 6, 4, 1, '#d9b26a');
        break;
      }
      case 'spike_trap': {
        // Taban
        ip(1, 12, 14, 2, O); ip(2, 12, 12, 1, '#6e4a2b');
        // Kazıklar
        for (const x of [3, 7, 11]) { ip(x, 5, 2, 7, O); ip(x, 5, 1, 6, '#b8c0c8'); ip(x, 5, 1, 2, '#e3ebee'); }
        ip(2, 11, 12, 1, '#3f4851');
        break;
      }
      case 'raw_fish': {
        // Gövde
        ip(3, 7, 9, 5, O); ip(4, 7, 7, 4, '#6f9fb5'); ip(4, 7, 7, 2, '#9fc6d6'); ip(4, 10, 7, 1, '#4f7a8f');
        // Kuyruk ve göz
        ip(12, 7, 2, 2, O); ip(13, 6, 2, 2, '#6f9fb5'); ip(12, 10, 2, 2, O); ip(13, 11, 2, 2, '#6f9fb5');
        ip(5, 8, 1, 1, '#1b2a33'); ip(3, 8, 1, 1, '#1b2a33');
        break;
      }
      case 'cooked_fish': {
        // Pişmiş gövde
        ip(3, 7, 9, 5, O); ip(4, 7, 7, 4, '#c9763e'); ip(4, 7, 7, 2, '#e8a25e'); ip(4, 10, 7, 1, '#8f4a22');
        ip(12, 7, 2, 2, O); ip(13, 6, 2, 2, '#c9763e'); ip(12, 10, 2, 2, O); ip(13, 11, 2, 2, '#c9763e');
        ip(5, 8, 1, 1, '#2a120c');
        // Buhar
        ip(6, 2, 1, 3, '#d8d2c0'); ip(9, 3, 1, 2, '#d8d2c0');
        break;
      }
      case 'fishing_rod': {
        // Kamış sap
        pxLine(g, 2, 14, 11, 3, O, 3); pxLine(g, 2, 14, 11, 3, '#8a5a32', 1);
        // Misina ve iğne
        pxLine(g, 11, 3, 13, 9, '#d8d2c0', 1); pxLine(g, 13, 9, 12, 12, '#d8d2c0', 1);
        ip(11, 12, 2, 2, O); ip(11, 12, 1, 1, '#c9ccd0');
        // Şamandıra ve makara
        ip(8, 7, 2, 2, '#e85a4c'); ip(8, 7, 1, 1, '#ff9a7e');
        ip(3, 12, 3, 3, O); ip(4, 12, 2, 2, '#c9a26b');
        break;
      }
      case 'smoke_bomb': {
        // Gövde
        ip(4, 6, 9, 8, O); ip(5, 7, 7, 6, '#3a3f46'); ip(5, 7, 7, 2, '#5a616a'); ip(6, 10, 5, 2, '#2a2e34');
        // Fitil
        ip(9, 3, 2, 4, '#c9a26b'); ip(10, 1, 2, 3, '#e8a25e'); ip(11, 1, 1, 1, '#fff0a0');
        // Duman
        ip(2, 5, 3, 2, '#aeb4b8'); ip(1, 3, 2, 2, '#c9ced1');
        break;
      }
      case 'salve': {
        // Kavanoz
        ip(3, 7, 10, 7, O); ip(4, 7, 8, 6, '#7fb6a0'); ip(4, 7, 8, 2, '#a8d8c2');
        ip(3, 4, 10, 3, O); ip(4, 5, 8, 1, '#c9a26b');
        // Merhem ve yaprak
        ip(5, 9, 6, 3, '#6aa84e'); ip(6, 9, 3, 1, '#9bd36a');
        ip(11, 3, 3, 2, '#4d833e'); ip(12, 2, 2, 2, '#7bb653');
        break;
      }
      case 'shelter': {
        // A çatı karkası
        pxLine(g, 8, 2, 1, 13, O, 3); pxLine(g, 8, 2, 15, 13, O, 3);
        pxLine(g, 8, 3, 2, 13, '#b78950', 1); pxLine(g, 8, 3, 14, 13, '#8a5f36', 1);
        // Saz örtüsü
        for (let i = 0; i < 5; i++) {
          const yy = 5 + i * 2;
          ip(8 - i * 1 - 1, yy, i * 1 + 2, 1, i % 2 ? '#d7b46a' : '#e7c982');
          ip(8 + 1, yy, i + 1, 1, i % 2 ? '#9c743f' : '#b88a4f');
        }
        // Koyu giriş ve yatak rulosu
        ip(7, 9, 3, 5, '#1c130d'); ip(8, 8, 1, 6, '#2a1d13');
        ip(12, 11, 3, 2, '#b45a45'); ip(13, 11, 1, 2, '#e08163');
        ip(2, 13, 12, 2, O); ip(3, 13, 10, 1, '#6e4a2b');
        break;
      }
      // ---------- Altın / elmas eşya ikonları ----------
      case 'gold_ore': {
        // Kaya parçası içinde parıldayan altın damarları
        ip(3, 5, 10, 8, O); ip(4, 6, 8, 6, '#5c5850'); ip(4, 6, 8, 2, '#8a8474'); ip(5, 10, 6, 2, '#3f3d38');
        ip(5, 7, 3, 2, '#f2c14e'); ip(6, 7, 1, 1, '#fff6c8'); ip(9, 9, 3, 2, '#d99a2b'); ip(10, 8, 1, 1, '#ffe98a');
        ip(8, 5, 2, 2, '#f2c14e'); ip(8, 5, 1, 1, '#fff6c8'); ip(4, 11, 2, 1, '#b8860b');
        ip(12, 4, 1, 1, '#fff6c8'); ip(2, 9, 1, 1, '#fff6c8');
        break;
      }
      case 'gold_bar': {
        // Yığın külçe: üst yüzey açık, alt kenar koyu
        ip(4, 6, 8, 2, O); ip(3, 8, 10, 2, O); ip(2, 10, 12, 4, O);
        ip(5, 6, 6, 2, '#ffe98a'); ip(4, 8, 8, 2, '#ffd24a'); ip(3, 10, 10, 3, '#f2c14e'); ip(3, 12, 10, 1, '#b8860b');
        ip(5, 6, 4, 1, '#fff6c8'); ip(4, 9, 3, 1, '#fff2a8'); ip(9, 10, 2, 1, '#ffe98a');
        ip(11, 11, 2, 1, '#c9932b'); ip(12, 5, 1, 1, '#fff6c8'); ip(2, 6, 1, 1, '#fff6c8');
        break;
      }
      case 'diamond': {
        // Kesilmiş elmas: geniş taç, sivri alt uç ve parıltılar
        ip(6, 2, 4, 1, O); ip(4, 3, 8, 1, O); ip(3, 4, 10, 1, O); ip(2, 5, 12, 1, O);
        ip(3, 6, 10, 1, O); ip(4, 7, 8, 1, O); ip(5, 8, 6, 1, O); ip(6, 9, 4, 1, O); ip(7, 10, 2, 1, O);
        ip(6, 3, 4, 1, '#d6faff'); ip(4, 4, 8, 1, '#b9f4ff'); ip(3, 5, 10, 1, '#8fe9ff');
        ip(4, 6, 8, 1, '#69d5ef'); ip(5, 7, 6, 1, '#4bbcd9'); ip(6, 8, 4, 1, '#3aa3c4'); ip(7, 9, 2, 1, '#2f8aab');
        ip(5, 4, 2, 1, '#ffffff'); ip(4, 5, 2, 1, '#e8fdff'); ip(9, 5, 2, 1, '#b3f0ff'); ip(7, 3, 2, 1, '#ffffff');
        ip(12, 3, 1, 1, '#ffffff'); ip(2, 7, 1, 1, '#c9f6ff'); ip(12, 8, 1, 1, '#8fe9ff');
        break;
      }
      case 'diamond_spear': {
        // Sağlam sap, altın bilezik ve elmas uç
        pxLine(g, 2, 15, 11, 6, O, 4); pxLine(g, 2, 15, 11, 6, '#5b3a22', 2); pxLine(g, 3, 14, 10, 6, '#8a5f3c', 1);
        ip(8, 6, 4, 1, '#ffd24a'); ip(9, 7, 3, 1, '#c9932b');
        ip(9, 2, 3, 2, O); ip(11, 3, 2, 3, O); ip(12, 5, 2, 2, O); ip(13, 6, 1, 1, O);
        ip(10, 3, 2, 2, '#8fe9ff'); ip(11, 4, 2, 2, '#3fa7c4'); ip(12, 6, 1, 1, '#e8fdff'); ip(10, 3, 1, 1, '#ffffff');
        ip(13, 3, 1, 1, '#e8fdff'); ip(9, 8, 1, 1, '#ffffff');
        break;
      }
      case 'gold_lantern': {
        // Altın çerçeveli usta işi lamba
        ip(6, 1, 4, 2, O); ip(7, 2, 2, 2, '#ffd24a');
        ip(4, 4, 8, 2, O); ip(4, 12, 8, 2, O); ip(3, 5, 2, 8, O); ip(11, 5, 2, 8, O);
        ip(4, 5, 8, 7, '#b8860b'); ip(4, 5, 8, 1, '#ffe98a'); ip(4, 11, 8, 1, '#8a6414');
        ip(5, 6, 6, 5, '#fff2b0'); ip(6, 7, 4, 3, '#ffd24a'); ip(7, 8, 2, 2, '#fffbe6'); ip(5, 6, 1, 5, '#ffffff');
        ip(4, 13, 8, 2, O); ip(5, 13, 6, 1, '#ffd24a');
        ip(1, 3, 1, 1, '#fff2a8'); ip(14, 10, 1, 1, '#fff2a8'); ip(14, 2, 1, 1, '#ffe98a');
        break;
      }
      default: px(g, 3, 3, 10, 10, '#555');
    }
  }

  /** İkonu (arayüz veya eşya) önbellekten alır; yoksa üretir. */
  function getIcon(name) {
    if (ICON_CACHE.has(name)) return ICON_CACHE.get(name);
    let c = null;
    if (UI_ICON_DEFS[name]) c = buildUIIcon(name);
    else if (ITEMS[name]) c = createCanvas(16, 16, (g) => drawItemIcon(g, name));
    if (!c) c = createCanvas(16, 16, (g) => px(g, 4, 4, 8, 8, '#555'));
    ICON_CACHE.set(name, c);
    return c;
  }
  /** DOM canvas'ına ikonu ölçekleyerek çizer. */
  function paintIcon(canvasEl, name) {
    if (!canvasEl) return;
    const g = canvasEl.getContext('2d');
    g.imageSmoothingEnabled = false;
    g.clearRect(0, 0, canvasEl.width, canvasEl.height);
    g.drawImage(getIcon(name), 0, 0, canvasEl.width, canvasEl.height);
  }
  /** data-icon niteliği taşıyan tüm canvas'ları doldurur. */
  function hydrateIcons(root = document) {
    $$('canvas[data-icon]', root).forEach((c) => paintIcon(c, c.dataset.icon));
  }
  /** Yeni bir ikon canvas'ı oluşturur (slot, bildirim, tarif kartları için). */
  function makeIconCanvas(name, w = 32, h = 32, className = '') {
    const c = document.createElement('canvas');
    c.width = w; c.height = h;
    if (className) c.className = className;
    paintIcon(c, name);
    return c;
  }

  // ---------- Sprite yardımcıları ----------
  function ellipseShadow(g, cx, cy, rx, ry, alpha = 0.25) {
    g.save();
    g.fillStyle = `rgba(6, 20, 12, ${alpha})`;
    g.beginPath(); g.ellipse(cx, cy, rx, ry, 0, 0, Math.PI * 2); g.fill();
    g.restore();
  }
  /** Verilen dairelerin birleşiminden yumuşak gölgeli, benekli bir taç yaprağı kütlesi çizer. */
  function paintCanopy(g, circles, pal, rng, seed, opts = {}) {
    const outline = opts.outline || '#0e261a';
    let minX = 999, maxX = -999, minY = 999, maxY = -999;
    for (const [x, y, r] of circles) {
      minX = Math.min(minX, x - r - 2); maxX = Math.max(maxX, x + r + 2);
      minY = Math.min(minY, y - r - 2); maxY = Math.max(maxY, y + r + 2);
    }
    let cx = 0, cy = 0, cr = 0;
    for (const c of circles) { cx += c[0] * c[2]; cy += c[1] * c[2]; cr += c[2]; }
    cx /= cr; cy /= cr;
    const inside = (x, y) => {
      for (let i = 0; i < circles.length; i++) {
        const c = circles[i], dx = x + 0.5 - c[0], dy = y + 0.5 - c[1];
        if (dx * dx + dy * dy <= c[2] * c[2]) return true;
      }
      return false;
    };
    // 1) Dış kontur: daireleri 1.3 px büyütülmüş halde tara
    for (let y = Math.floor(minY) - 1; y <= maxY + 1; y++) {
      for (let x = Math.floor(minX) - 1; x <= maxX + 1; x++) {
        let hit = false;
        for (let i = 0; i < circles.length; i++) {
          const c = circles[i], dx = x + 0.5 - c[0], dy = y + 0.5 - c[1], rr = c[2] + 1.25;
          if (dx * dx + dy * dy <= rr * rr) { hit = true; break; }
        }
        if (hit) px(g, x, y, 1, 1, outline);
      }
    }
    // 2) İç dolgu: ışık sol üstten gelir; gürültü ile yaprak kümeleri oluşur
    const rx = Math.max(8, (maxX - minX) * 0.5), ry = Math.max(8, (maxY - minY) * 0.5);
    for (let y = Math.floor(minY); y <= maxY; y++) {
      for (let x = Math.floor(minX); x <= maxX; x++) {
        if (!inside(x, y)) continue;
        const nx = (x - cx) / rx, ny = (y - cy) / ry;
        const n = valueNoise(x * 0.34, y * 0.34, seed) - 0.5;
        const n2 = hash2(x, y, seed + 17) - 0.5;
        let t = 0.52 - nx * 0.3 - ny * 0.4 + n * 0.62 + n2 * 0.16;
        const rim = !inside(x - 1, y) || !inside(x + 1, y) || !inside(x, y - 1) || !inside(x, y + 1);
        if (rim) t -= 0.3;
        // alt kısımlar daha koyu
        if (ny > 0.45) t -= 0.1;
        const idx = t > 0.74 ? 5 : t > 0.62 ? 4 : t > 0.5 ? 3 : t > 0.37 ? 2 : t > 0.24 ? 1 : 0;
        px(g, x, y, 1, 1, pal[idx]);
      }
    }
    // 3) Ekstra yaprak parıltıları (küçük kümeler)
    if (!opts.noHighlights) {
      const nClusters = opts.highlightClusters ?? 10;
      for (let i = 0; i < nClusters; i++) {
        const a = rng() * Math.PI * 2, rr = Math.sqrt(rng()) * cr * 0.62;
        const hx = Math.round(cx + Math.cos(a) * rr * 0.8 - 4), hy = Math.round(cy + Math.sin(a) * rr * 0.7 - 4);
        if (inside(hx, hy) && inside(hx + 2, hy + 1)) {
          const col = pal[rng() < 0.35 ? 5 : 4];
          px(g, hx, hy, 2, 1, col); px(g, hx + 1, hy + 1, 2, 1, col); px(g, hx + 1, hy, 1, 1, pal[5]);
        }
      }
    }
  }
  /** Ağaç gövdesi çizer. halfW: gövde yarı kalınlığı. */
  function drawOakTrunk(g, cx, base, topY, rng, halfW = 4) {
    px(g, cx - halfW - 3, base - 3, halfW * 2 + 6, 3, '#2a1b11');
    px(g, cx - halfW - 2, base - 5, halfW * 2 + 4, 3, '#3a2517');
    px(g, cx - halfW - 1, topY, halfW * 2 + 2, base - topY - 3, '#2a1b11');
    px(g, cx - halfW, topY + 1, halfW * 2, base - topY - 5, '#3d2818');
    px(g, cx - halfW + 1, topY + 2, halfW * 2 - 2, base - topY - 7, '#5e3c22');
    px(g, cx - halfW + 1, topY + 3, Math.max(1, halfW - 2), base - topY - 10, '#7b5331');
    px(g, cx + 1, topY + 5, 1, base - topY - 10, '#452d1b');
    px(g, cx - 2, topY + 7, 3, 2, '#2f1e12'); px(g, cx - 1, topY + 7, 1, 1, '#6d4829');
    px(g, cx + halfW - 3, topY + 12, 2, 2, '#3c2818');
    // Yosun ve sarmaşık izleri
    px(g, cx - halfW - 1, base - 9, 2, 5, '#3e6336'); px(g, cx - halfW, base - 7, 1, 3, '#5b8646');
    px(g, cx + halfW - 2, base - 13, 1, 5, '#31512d');
    // Kök çıkıntıları
    px(g, cx - halfW - 4, base - 2, 4, 2, '#2a1b11'); px(g, cx + halfW, base - 2, 4, 2, '#2a1b11');
    px(g, cx - halfW - 2, base - 1, 3, 1, '#4a301c'); px(g, cx + halfW - 1, base - 1, 3, 1, '#4a301c');
  }

  // ---------- Oyuncu sprite'ları (ASCII piksel haritaları) ----------
  const PLAYER_PAL = {
    o: '#1c1410', h: '#3f2618', H: '#5b3821', G: '#7d5030',
    s: '#f2b987', S: '#cf9166', L: '#ffd3a5', e: '#261812', m: '#a85f47',
    r: '#c85b3a', R: '#e27c52', j: '#3a7a63', J: '#5da286', k: '#275548',
    p: '#5b4033', P: '#74533f', t: '#2f211a', T: '#4a3428',
    b: '#8b5c35', B: '#5e3c22', l: '#b27b48', g: '#e0b84f'
  };
  // Karakter görünümü: saç, ten ve kıyafet paletleri birleştirilerek oyuncu sprite'ı üretilir
  const LOOKS = {
    hair: {
      brown: { h: '#3f2618', H: '#5b3821', G: '#7d5030' },
      black: { h: '#17121a', H: '#2a2230', G: '#463a4c' },
      blond: { h: '#8a6420', H: '#c99a3e', G: '#f0cf7a' },
      red: { h: '#5e2317', H: '#8c3520', G: '#c25a2e' },
      silver: { h: '#6b6f74', H: '#9aa0a6', G: '#d3d8dc' }
    },
    skin: {
      light: { s: '#f2b987', S: '#cf9166', L: '#ffd3a5', m: '#a85f47' },
      tan: { s: '#d99a63', S: '#b07645', L: '#f0bd8a', m: '#8a4f33' },
      deep: { s: '#8f5a3c', S: '#6f4229', L: '#b57a54', m: '#5a3020' }
    },
    outfit: {
      green: { j: '#3a7a63', J: '#5da286', k: '#275548' },
      blue: { j: '#3a5f8a', J: '#5d86b5', k: '#274463' },
      rust: { j: '#8a4a32', J: '#b56a45', k: '#5e2f1f' },
      violet: { j: '#5f3a7a', J: '#8a5da2', k: '#3f2755' }
    }
  };
  const LOOK_LABELS = { hair: 'Saç', skin: 'Ten', outfit: 'Kıyafet' };
  const LOOK_NAMES = {
    hair: { brown: 'Kahverengi', black: 'Siyah', blond: 'Sarı', red: 'Kızıl', silver: 'Gümüş' },
    skin: { light: 'Açık', tan: 'Buğday', deep: 'Koyu' },
    outfit: { green: 'Orman Yeşili', blue: 'Gök Mavisi', rust: 'Pas Turuncusu', violet: 'Mor Gece' }
  };
  const DEFAULT_LOOK = { hair: 'brown', skin: 'light', outfit: 'green' };
  let Character = { ...DEFAULT_LOOK };

  const PLAYER_MAPS = {
    down: [
      '................', '................', '.....oooooo.....', '....ohHHHHho....',
      '...ohHGGHHHho...', '..oHHGGHHHHHho..', '..oHHHHHHHHhho..', '..ohhsssssshho..',
      '..ohssLsssSsho..', '..ohssessessho..', '..ohsSesseSsho..', '...oSssmmssSo...',
      '....osssssso....', '...orrRRRRrro...', '..ojjRrrrrjjko..', '..oJjjrrjjjkko..',
      '..oJjjjjjjjkko..', '..oJjJjjjjjkko..', '..oJjjjjjjjkko..', '..obbbbggbbbbo..',
      '..oppppppppppo..', '..opppo..opppo..', '..ottto..ottto..', '..otto....otto..'
    ],
    up: [
      '................', '................', '.....oooooo.....', '....ohHHHHho....',
      '...ohHGGHHHho...', '..oHHGGHHHHHho..', '..oHHHHHHHHhho..', '..ohHHHHHHHHho..',
      '..ohHhHHHHhHho..', '..ohhhHHHHhhho..', '..ohhSssssSsho..', '...oSssssssSo...',
      '....osssssso....', '...orrRRRRrro...', '..ojjRrrrrjjko..', '..oJjRrrrrjjko..',
      '..oJjbllllbkko..', '..oJjblBBlbkko..', '..oJjbllllbkko..', '..obbbbgbbbbbo..',
      '..oppppppppppo..', '..opppo..opppo..', '..ottto..ottto..', '..otto....otto..'
    ],
    right: [
      '................', '................', '....oooooo......', '...ohHHHHho.....',
      '..ohHGGHHHho....', '..oHHGGHHHHho...', '.oHHHHHHHHHhho..', '.ohhhhhHHHHhho..',
      '.ohhhhsssssso...', '.ohhhhsssessso..', '.ohhhhsSsessso..', '..ohhhssssmso...',
      '...ohhsssssso...', '...orrRRRRro....', '.oBbbjRrrjjko...', '.oBbbjjrrjjko...',
      '.oBbbjJjjjjko...', '.oBbbjJjJjjko...', '.oBbbjjJjjjko...', '.oBbbbbggbbbo...',
      '...oppppppppo...', '...oppppppppo...', '...ottto.ottto..', '...otto...otto..'
    ]
  };
  const PLAYER_LEGS = {
    down: {
      idle: ['..opppo..opppo..', '..ottto..ottto..', '..otto....otto..'],
      a: ['..opppo..opppo..', '..ottto..opppo..', '..otto...ottto..'],
      b: ['..opppo..opppo..', '..opppo..ottto..', '..ottto...otto..']
    },
    up: {
      idle: ['..opppo..opppo..', '..ottto..ottto..', '..otto....otto..'],
      a: ['..opppo..opppo..', '..ottto..opppo..', '..otto...ottto..'],
      b: ['..opppo..opppo..', '..opppo..ottto..', '..ottto...otto..']
    },
    right: {
      idle: ['...oppppppppo...', '...ottto.ottto..', '...otto...otto..'],
      a: ['...oppppppppo...', '..ottto...ottto.', '..otto.....otto.'],
      b: ['...oppppppppo...', '...ottto.ottto..', '....otto.otto...']
    }
  };
  function flipCanvas(src) {
    return createCanvas(src.width, src.height, (g) => { g.translate(src.width, 0); g.scale(-1, 1); g.drawImage(src, 0, 0); });
  }
  /** Seçili görünümden (saç/ten/kıyafet) oyuncu paletini üretir. */
  function playerPalette(cfg = Character) {
    return {
      ...PLAYER_PAL,
      ...(LOOKS.skin[cfg.skin] || LOOKS.skin.light),
      ...(LOOKS.hair[cfg.hair] || LOOKS.hair.brown),
      ...(LOOKS.outfit[cfg.outfit] || LOOKS.outfit.green)
    };
  }
  function buildPlayerFrames(dir) {
    const base = PLAYER_MAPS[dir];
    const legs = PLAYER_LEGS[dir];
    const variants = [legs.idle, legs.a, legs.idle, legs.b];
    return variants.map((leg) => {
      const rows = base.slice();
      rows[21] = leg[0]; rows[22] = leg[1]; rows[23] = leg[2];
      return createCanvas(16, 24, (g) => blitMap(g, rows, playerPalette()));
    });
  }

  // ---------- Karakter görünümü ----------
  /** Kayıttan gelen görünümü geçerli seçeneklerle sınırlar. */
  function normalizeLook(cfg) {
    const out = { ...DEFAULT_LOOK };
    if (!cfg || typeof cfg !== 'object') return out;
    for (const key of Object.keys(DEFAULT_LOOK)) {
      if (LOOKS[key] && LOOKS[key][cfg[key]]) out[key] = cfg[key];
    }
    return out;
  }
  /** Görünümü uygular: oyuncu sprite'larını, portreyi ve önizlemeleri yeniler. */
  function applyAppearance(cfg) {
    Character = normalizeLook(cfg);
    for (const dir of ['down', 'up', 'right']) Sprites.player[dir] = buildPlayerFrames(dir);
    Sprites.player.left = Sprites.player.right.map(flipCanvas);
    drawPortrait();
    drawLookPreviews();
  }
  /** Menüdeki küçük ve görünüm penceresindeki büyük karakter önizlemesi. */
  function drawLookPreviews() {
    const paint = (canvas, scale) => {
      if (!canvas) return;
      const g = canvas.getContext('2d');
      g.imageSmoothingEnabled = false;
      g.clearRect(0, 0, canvas.width, canvas.height);
      const fr = Sprites.player.down[0];
      if (fr) g.drawImage(fr, 0, 0, 16, 24, 0, 0, 16 * scale, 24 * scale);
    };
    paint(UI['menu-look-canvas'], 2);
    paint(UI['appearance-preview'], 4);
  }
  /** Saç / ten / kıyafet seçeneklerini renk örnekleriyle oluşturur. */
  function renderLookOptions() {
    for (const group of ['hair', 'skin', 'outfit']) {
      const wrap = UI['look-' + group];
      if (!wrap) continue;
      wrap.innerHTML = '';
      for (const key of Object.keys(LOOKS[group])) {
        const b = document.createElement('button');
        b.type = 'button';
        b.className = 'look-swatch' + (Character[group] === key ? ' selected' : '');
        b.title = LOOK_NAMES[group][key] || key;
        const dot = document.createElement('span');
        dot.className = 'look-dot';
        dot.style.background = group === 'hair' ? LOOKS.hair[key].H : group === 'skin' ? LOOKS.skin[key].s : LOOKS.outfit[key].J;
        const tx = document.createElement('span'); tx.textContent = LOOK_NAMES[group][key] || key;
        b.appendChild(dot); b.appendChild(tx);
        b.addEventListener('click', () => {
          Character[group] = key;
          Settings.appearance = { ...Character };
          saveSettings();
          applyAppearance(Character);
          renderLookOptions();
          Sound.unlock(); Sound.play('ui');
        });
        wrap.appendChild(b);
      }
    }
  }
  function openLookMenu() {
    if (G.mode !== 'menu') return;
    G.lookOpen = true;
    renderLookOptions();
    drawLookPreviews();
    syncScreens();
    Sound.unlock(); Sound.play('ui');
  }
  function closeLookMenu() {
    G.lookOpen = false;
    syncScreens();
    Sound.play('ui');
  }

  // ---------- Yaratık sprite'ı (Gölge Dişi) ----------
  const STALKER_MAP = [
    '..........................', '..........................', '..........................', '.................oo....oo.',
    '................oso..oso..', '....oo.........oddoooddo..', '...oWdo.......oddddddddo..', '..oWmdo......odddmdddddoo.',
    '.oWmmdo.....oddmmllddddo..', '.oWmmmdo...oddmmllmmdddo..', '.oWmmmmdoooddmmmlmmdddddo.', '.oWmmmmmdmmmmmmmmmdmmeddo.',
    '.oWmmmmmmmmmmmmmmmdmmdddo.', '..oWmmmmmmmmmmmmmmdddddo..', '..oWmdddddddddddddddoo....', '..oWdo.oddo...oddo.oddo...',
    '..oWdo.oddo...oddo.oddo...', '..otoo.otoo...otoo.otoo...', '..oooo.oooo...oooo.oooo...', '..........................'
  ];
  const STALKER_PAL = {
    o: '#100d18', d: '#211d33', m: '#3a3154', l: '#594c80', e: '#ff4f6d', t: '#e9dfe6', W: '#6d5c96', s: '#a58cc9'
  };
  function buildStalkerFrames() {
    // 4 yürüyüş karesi: bacak sütunlarını kaydırarak canlı bir koşu hissi verir
    const legRows = [15, 16, 17, 18, 19];
    const frames = [];
    for (let f = 0; f < 4; f++) {
      const rows = STALKER_MAP.slice();
      if (f === 1) {
        rows[15] = '..oWdo.oddo...oddo.oddo...'; rows[16] = '..otoo.oddo...otoo.oddo...';
        rows[17] = '..oooo.otoo...oooo.otoo...'; rows[18] = '.......oooo..........oooo.'; rows[19] = rows[19];
      } else if (f === 3) {
        rows[15] = '..oWdo...oddo.oddo...oddo.'; rows[16] = '..otoo...oddo.otoo...oddo.';
        rows[17] = '..oooo...otoo.oooo...otoo.'; rows[18] = '.........oooo........oooo.';
      }
      frames.push(createCanvas(26, 20, (g) => blitMap(g, rows, STALKER_PAL)));
    }
    return frames;
  }
  // Daha iri, ağır "Puslu Pençe" varyantı için renk paleti
  const BRUTE_PAL = { o: '#120b14', d: '#2d1e30', m: '#4a2f49', l: '#6f4564', e: '#ff7a3c', t: '#f2e7da', W: '#7e4a67', s: '#c7a2cc' };

  // ---------- Portre ----------
  function drawPortrait() {
    const c = $('#portrait-canvas');
    if (!c) return;
    const g = c.getContext('2d');
    g.imageSmoothingEnabled = false;
    g.clearRect(0, 0, 48, 48);
    const frame = Sprites.player.down[0];
    g.drawImage(frame, 2, 2, 12, 12, 0, 0, 48, 48);
  }

  // ---------- Ağaç, kaya, çalı ve bitki sprite üreticileri ----------
  const LEAF_PALS = {
    oak: ['#1b4630', '#255c38', '#347542', '#488f4c', '#63ab56', '#8ac867'],
    pine: ['#123228', '#1b4331', '#24563a', '#2f6d44', '#40874e', '#5ea25e'],
    birch: ['#2c5730', '#3d7036', '#528b3c', '#6da447', '#8fbd59', '#b7da79'],
    bush: ['#1c4630', '#275b36', '#35733d', '#4a8c47', '#65a753', '#8ac565'],
    ancient: ['#163a2c', '#215039', '#2f6842', '#40834c', '#589b53', '#80bd64']
  };
  const ROCK_PAL = ['#39424b', '#4a545e', '#5f6a74', '#7b8790', '#9da8ae', '#c4cccb'];
  const FLOWER_PALS = {
    white: ['#f5f0dc', '#fffbea', '#c9c3aa'], yellow: ['#ffd24f', '#fff09a', '#d99a2a'],
    purple: ['#b07adf', '#e0b6ff', '#7a4eab'], pink: ['#f28aa8', '#ffc0d1', '#b95b7b'],
    blue: ['#6ab5ee', '#b5e1ff', '#3c7eb8'], red: ['#e85a4c', '#ff9a7e', '#a7302c']
  };

  function makeOak(rng, seed, big = false) {
    const W = big ? 92 : 56, H = big ? 98 : 70, cx = W >> 1, base = H - 2;
    const pal = big ? LEAF_PALS.ancient : LEAF_PALS.oak;
    return createCanvas(W, H, (g) => {
      ellipseShadow(g, cx, base - 1, big ? 32 : 19, big ? 11 : 6, 0.28);
      drawOakTrunk(g, cx, base, base - (big ? 46 : 23), rng, big ? 8 : 4);
      const cy = base - (big ? 62 : 42);
      const offs = big
        ? [[0, -8, 22], [-19, -1, 18], [18, -2, 18], [0, 10, 21], [-22, 16, 13], [21, 17, 14], [-12, -19, 13], [13, -18, 12], [0, 22, 15], [27, 5, 12], [-27, 4, 12]]
        : [[0, -5, 14], [-11, 0, 11], [11, 0, 11], [0, 5, 13], [-9, 9, 9], [9, 10, 9], [-15, -7, 8], [14, -8, 8], [0, -15, 8]];
      const circles = offs.map(([ox, oy, r]) => [
        cx + ox + (rng() - 0.5) * (big ? 3 : 2), cy + oy + (rng() - 0.5) * (big ? 3 : 2), r * (0.93 + rng() * 0.14)
      ]);
      paintCanopy(g, circles, pal, rng, seed, { highlightClusters: big ? 24 : 10 });
      if (big) {
        // Kadim ağaca asılı sarmaşıklar ve parlayan mantarlar
        for (let i = 0; i < 6; i++) {
          const vx = cx - 28 + i * 11 + Math.floor(rng() * 3), vy = cy + 14 + Math.floor(rng() * 10);
          const len = 8 + Math.floor(rng() * 12);
          for (let k = 0; k < len; k++) px(g, vx + Math.round(Math.sin(k * 0.7 + i) * 1.2), vy + k, 1, 1, k % 3 === 0 ? '#5b9a4d' : '#3f7a40');
        }
        px(g, cx - 15, base - 20, 3, 2, '#8fe1c8'); px(g, cx - 14, base - 18, 1, 2, '#e3fff4');
        px(g, cx + 11, base - 24, 3, 2, '#8fe1c8'); px(g, cx + 12, base - 22, 1, 2, '#e3fff4');
        px(g, cx - 2, base - 15, 2, 2, '#79d0ba');
      }
    });
  }

  function makePine(rng, variant) {
    const W = 50, H = 78, cx = 25, base = H - 3, seed = 310 + variant * 13;
    return createCanvas(W, H, (g) => {
      ellipseShadow(g, cx, base - 1, 16, 5, 0.27);
      // Gövde
      px(g, cx - 3, 50, 6, base - 50, '#2a1b11');
      px(g, cx - 2, 50, 4, base - 51, '#5a3a22');
      px(g, cx - 2, 52, 1, base - 54, '#7c5632');
      px(g, cx + 1, 54, 1, base - 56, '#3d2818');
      px(g, cx - 4, base - 2, 8, 2, '#2a1b11');
      // Katmanlar: alttan üste doğru çizilir, üst katmanlar altları örter
      const tiers = [
        [40, 61, 21.5], [30, 51, 17.5], [21, 41, 14], [13, 31, 10.5], [6, 22, 7.5], [1, 14, 4.5]
      ].map(([top, bottom, hw]) => [top + (rng() - 0.5) * 1.5, bottom + (rng() - 0.5) * 1.5, hw * (0.93 + rng() * 0.14)]);
      const outline = '#0c241c', pal = LEAF_PALS.pine;
      for (const t of tiers) {
        const [top, bottom, hw] = t;
        const halfAt = (y, grow = 0) => {
          if (y < top - grow || y > bottom + grow) return -1;
          const p = clamp((y - (top - grow)) / (bottom - top + grow * 2), 0, 1);
          return hw * Math.pow(p, 0.9) + grow;
        };
        // Kontur
        for (let y = Math.floor(top) - 2; y <= Math.ceil(bottom) + 2; y++) {
          const h = halfAt(y, 1.2);
          if (h < 0) continue;
          for (let x = Math.floor(cx - h - 1); x <= Math.ceil(cx + h + 1); x++) {
            if (Math.abs(x + 0.5 - cx) <= h) px(g, x, y, 1, 1, outline);
          }
        }
        // Dolgu
        for (let y = Math.floor(top); y <= Math.ceil(bottom); y++) {
          const h = halfAt(y, 0);
          if (h < 0.4) continue;
          const prog = clamp((y - top) / (bottom - top), 0, 1);
          for (let x = Math.floor(cx - h); x <= Math.ceil(cx + h); x++) {
            const dx = x + 0.5 - cx;
            if (Math.abs(dx) > h) continue;
            const n = hash2(x, y, seed) - 0.5;
            let t2 = 0.52 - (dx / Math.max(1, h)) * 0.27 + (prog - 0.5) * 0.1 + n * 0.34;
            if (prog > 0.84) t2 -= 0.2;
            const idx = t2 > 0.72 ? 5 : t2 > 0.61 ? 4 : t2 > 0.49 ? 3 : t2 > 0.36 ? 2 : t2 > 0.23 ? 1 : 0;
            px(g, x, y, 1, 1, pal[idx]);
          }
        }
        // Alt kenarda küçük püskül oyukları
        const by = Math.round(bottom);
        for (let x = Math.floor(cx - hw); x <= Math.ceil(cx + hw); x++) {
          if (((x + variant * 2) & 3) === 0) px(g, x, by, 1, 1, outline);
        }
      }
    });
  }

  function makeBirch(rng, seed) {
    const W = 44, H = 64, cx = 22, base = 61;
    return createCanvas(W, H, (g) => {
      ellipseShadow(g, cx, base - 1, 14, 5, 0.24);
      // Açık renkli huş gövdesi
      px(g, cx - 3, 36, 6, base - 36, '#2c2a22');
      px(g, cx - 2, 37, 4, base - 39, '#d7d2bf');
      px(g, cx - 2, 38, 1, base - 42, '#f0ecdd');
      px(g, cx + 1, 40, 1, base - 45, '#a9a590');
      for (let i = 0; i < 6; i++) px(g, cx - 2 + Math.floor(rng() * 3), 40 + i * 3.3, 2 + Math.floor(rng() * 2), 1, '#3a3930');
      px(g, cx - 4, base - 2, 8, 2, '#2c2a22');
      const circles = [[-7, 0, 8.5], [6, -2, 9], [0, -9, 8.5], [8, 6, 7], [-7, 7, 7], [0, 2, 8.5]].map(([ox, oy, r]) => [
        cx + ox + (rng() - 0.5) * 2, 23 + oy + (rng() - 0.5) * 2, r * (0.92 + rng() * 0.14)
      ]);
      paintCanopy(g, circles, LEAF_PALS.birch, rng, seed, { highlightClusters: 9, outline: '#142b1c' });
      // Aşağı sarkan yaprak tutamları
      for (let i = 0; i < 5; i++) { const lx = cx - 14 + i * 7; px(g, lx, 35 + (i % 2) * 2, 2, 3, i % 2 ? '#8fbd59' : '#6da447'); px(g, lx, 38, 1, 2, '#3d7036'); }
    });
  }

  function makeRock(rng, seed) {
    const W = 38, H = 32, cx = 19, base = 29;
    return createCanvas(W, H, (g) => {
      ellipseShadow(g, cx, base - 1, 14, 5, 0.28);
      const circles = [[-6, 0, 8], [4, -3, 9], [-1, 3, 8], [8, 3, 6], [-11, 4, 4.5]].map(([ox, oy, r]) => [
        cx + ox + (rng() - 0.5) * 1.4, 17 + oy + (rng() - 0.5) * 1.4, r * (0.94 + rng() * 0.1)
      ]);
      paintCanopy(g, circles, ROCK_PAL, rng, seed, { outline: '#1b2025', noHighlights: true });
      // Çatlaklar ve yosun
      pxLine(g, cx - 3, 8, cx - 1, 14, '#333c44', 1); pxLine(g, cx - 1, 14, cx - 4, 20, '#333c44', 1);
      pxLine(g, cx + 4, 7, cx + 6, 12, '#3a444c', 1); pxLine(g, cx + 6, 12, cx + 5, 16, '#3a444c', 1);
      px(g, cx - 9, 8, 4, 2, '#4d7d42'); px(g, cx - 8, 10, 2, 1, '#6da24f'); px(g, cx + 7, 17, 3, 2, '#3e6d3d');
      px(g, cx - 7, 7, 2, 1, '#98c46f');
    });
  }

  // ---------- Altın ve elmas damarı kayaları (maden cevherli sprite'lar) ----------
  const ORE_ROCK_PAL = {
    gold: ['#3c362a', '#4f4735', '#645a42', '#7f7350', '#9d9066', '#c0b384'],
    diamond: ['#2b3944', '#3a4b59', '#4d6172', '#647e8f', '#84a2b1', '#b3d0d9']
  };
  /** Maden damarı kayası üretir: kaya gövdesi + parıldayan cevher kristalleri. */
  function makeOreRock(rng, seed, kind) {
    const W = 40, H = 34, cx = 20, base = 31;
    const isGold = kind === 'gold';
    return createCanvas(W, H, (g) => {
      ellipseShadow(g, cx, base - 1, 15, 5, 0.3);
      const circles = [[-6, 0, 8.5], [4, -3, 9.5], [-1, 3, 8.5], [9, 3, 6], [-11, 4, 4.5], [1, -8, 5.5]].map(([ox, oy, r]) => [
        cx + ox + (rng() - 0.5) * 1.4, 19 + oy + (rng() - 0.5) * 1.4, r * (0.94 + rng() * 0.1)
      ]);
      paintCanopy(g, circles, ORE_ROCK_PAL[kind], rng, seed, { outline: isGold ? '#1c1812' : '#101820', noHighlights: true });
      // Çatlaklar
      pxLine(g, cx - 4, 9, cx - 2, 15, '#26241f', 1); pxLine(g, cx - 2, 15, cx - 5, 22, '#26241f', 1);
      pxLine(g, cx + 5, 8, cx + 7, 13, '#26241f', 1);
      // Cevher damarları: koyu çerçeve + ana renk + açık parıltı
      const main = isGold ? '#ffd24a' : '#8fe9ff';
      const dark = isGold ? '#b8860b' : '#3fa7c4';
      const hi = isGold ? '#fff6c8' : '#f0feff';
      const halo = isGold ? '#3a2c10' : '#14242e';
      const spots = isGold
        ? [[-8, 13, 3, 2], [-3, 18, 4, 3], [4, 11, 3, 3], [8, 17, 3, 2], [0, 8, 2, 2], [-9, 20, 2, 2], [5, 21, 2, 2]]
        : [[-7, 14, 3, 2], [-1, 19, 3, 3], [5, 12, 3, 3], [9, 18, 2, 2], [1, 9, 2, 2], [-9, 21, 2, 1]];
      for (const [ox, oy, w, h] of spots) {
        const x = cx + ox, y = oy;
        px(g, x - 1, y - 1, w + 2, h + 2, halo);
        px(g, x, y, w, h, main);
        px(g, x, y + h - 1, w, 1, dark);
        px(g, x, y, Math.max(1, w - 1), 1, hi);
      }
      // Parıltı kıvılcımları
      px(g, cx + 6, 8, 1, 1, '#ffffff'); px(g, cx - 10, 12, 1, 1, hi);
      if (!isGold) { px(g, cx + 10, 13, 1, 1, '#ffffff'); px(g, cx - 2, 15, 1, 1, hi); }
    });
  }

  function makeBush(rng, seed, berries) {
    const W = 36, H = 30, cx = 18, base = 27;
    return createCanvas(W, H, (g) => {
      ellipseShadow(g, cx, base - 1, 13, 4.5, 0.25);
      const circles = [[-6, 1, 7], [5, 0, 7], [0, -4, 7], [1, 5, 5], [-8, 5, 4], [8, 5, 4]].map(([ox, oy, r]) => [
        cx + ox + (rng() - 0.5) * 1.6, 15 + oy + (rng() - 0.5) * 1.6, r * (0.92 + rng() * 0.14)
      ]);
      const pal = berries ? LEAF_PALS.bush : ['#1c4030', '#254f35', '#2f623b', '#3d7641', '#4f8b49', '#669f54'];
      paintCanopy(g, circles, pal, rng, seed, { highlightClusters: 6, outline: '#10281b' });
      if (berries) {
        const spots = [[-7, 13], [2, 10], [8, 15], [-2, 19], [5, 20], [-10, 18], [11, 11]];
        for (const [bx, by] of spots) {
          px(g, cx + bx, by, 2, 3, '#8e2228'); px(g, cx + bx, by, 2, 2, '#e04a45'); px(g, cx + bx, by, 1, 1, '#ff927a');
        }
      }
    });
  }

  function makeFiber(rng) {
    const W = 27, H = 29, cx = 13, base = 27;
    return createCanvas(W, H, (g) => {
      ellipseShadow(g, cx, base - 1, 9, 3, 0.2);
      const n = 7;
      for (let i = 0; i < n; i++) {
        const t = i / (n - 1);
        const bx = 4 + t * 18, tx = 2 + t * 22 + (rng() - 0.5) * 3, ty = 6 + rng() * 6;
        const mx = (bx + tx) / 2 + (t - 0.5) * -4;
        const col = i % 2 ? '#3f7a3c' : '#569447';
        pxLine(g, bx, base - 1, mx, (base + ty) / 2, '#183420', 3);
        pxLine(g, mx, (base + ty) / 2, tx, ty, '#183420', 3);
        pxLine(g, bx, base - 2, mx, (base + ty) / 2, col, 1);
        pxLine(g, mx, (base + ty) / 2, tx, ty, i % 3 ? '#67a854' : '#4b8a43', 1);
        // Başak / tohum püskülü
        px(g, tx - 1, ty - 3, 3, 4, '#8f6f3d'); px(g, tx, ty - 2, 1, 3, '#ecd28f'); px(g, tx - 1, ty, 3, 1, '#d8b674');
        // Yaprak
        if (i % 2 === 0) pxLine(g, mx, (base + ty) / 2, mx + (i < 3 ? -4 : 4), (base + ty) / 2 - 3, '#79b85e', 2);
      }
    });
  }

  function makeBranch(rng) {
    const W = 27, H = 16, cx = 13, base = 13;
    return createCanvas(W, H, (g) => {
      ellipseShadow(g, 13, 12, 10, 2.5, 0.22);
      pxLine(g, 3, 11, 21, 5, '#24170d', 4); pxLine(g, 3, 11, 21, 5, '#704726', 2); pxLine(g, 4, 10, 19, 5, '#9e6c3c', 1);
      pxLine(g, 11, 8, 17, 12, '#24170d', 3); pxLine(g, 11, 8, 17, 12, '#85572f', 1);
      pxLine(g, 20, 6, 23, 2, '#2a3d22', 2); px(g, 22, 1, 3, 2, '#65a34f'); px(g, 23, 1, 1, 1, '#a8d777');
      px(g, 6, 8, 2, 2, '#5b9a48');
    });
  }

  function makeLog(rng) {
    return createCanvas(40, 25, (g) => {
      ellipseShadow(g, 20, 21, 16, 4, 0.28);
      // Gövde (yatay kütük)
      px(g, 8, 9, 26, 11, '#24170d'); px(g, 9, 10, 24, 8, '#7c4e2a'); px(g, 9, 10, 24, 2, '#a36c3c');
      px(g, 9, 15, 24, 2, '#5c3a20'); px(g, 9, 13, 24, 1, '#6b4325');
      for (let i = 0; i < 6; i++) px(g, 12 + i * 4, 11 + (i % 2), 1, 4, '#5c3a20');
      // Kesilmiş uç (halkalar)
      px(g, 5, 11, 3, 7, '#24170d'); px(g, 6, 10, 4, 9, '#24170d'); px(g, 7, 11, 2, 7, '#d2a66d');
      px(g, 7, 12, 1, 2, '#a17444'); px(g, 8, 15, 1, 2, '#a17444');
      // Yosun ve filiz
      px(g, 17, 9, 8, 2, '#4c8a43'); px(g, 18, 8, 4, 1, '#78b65a'); px(g, 30, 7, 3, 4, '#5b9a45'); px(g, 33, 5, 3, 2, '#7fbe5e');
      px(g, 35, 4, 2, 2, '#b1dc7b');
    });
  }

  function makeStump(rng, seed) {
    return createCanvas(28, 21, (g) => {
      ellipseShadow(g, 14, 17, 11, 3.5, 0.26);
      px(g, 7, 9, 14, 9, '#2a1b11'); px(g, 8, 10, 12, 7, '#5e3c22'); px(g, 8, 10, 4, 7, '#7d5432');
      px(g, 15, 11, 1, 6, '#3c2818'); px(g, 5, 15, 4, 3, '#2a1b11'); px(g, 19, 15, 4, 3, '#2a1b11');
      // Kesim yüzeyi
      px(g, 8, 7, 12, 4, '#2a1b11'); px(g, 9, 8, 10, 2, '#d2a66d'); px(g, 11, 8, 6, 1, '#a47644'); px(g, 13, 8, 2, 1, '#7e572f');
      px(g, 8, 10, 2, 4, '#456b3d');
    });
  }

  function makePebbles() {
    return createCanvas(24, 13, (g) => {
      ellipseShadow(g, 12, 10, 9, 2.5, 0.22);
      const rock = (x, y, w, h) => { px(g, x, y, w, h, '#1b2025'); px(g, x + 1, y + 1, w - 2, h - 2, '#6a757e'); px(g, x + 1, y + 1, w - 3, 1, '#9ea9af'); };
      rock(4, 6, 7, 5); rock(11, 5, 8, 6); rock(17, 8, 4, 3);
    });
  }

  function makeFlower(pal, variant) {
    return createCanvas(13, 16, (g) => {
      const cx = 6, base = 15;
      ellipseShadow(g, cx, base - 1, 4, 1.5, 0.18);
      pxLine(g, cx + (variant ? 1 : 0), base - 1, cx, 7, '#2c5b31', 2);
      pxLine(g, cx, 11, cx - 3, 9, '#4e8a44', 2); pxLine(g, cx, 10, cx + 3, 8, '#4e8a44', 2);
      px(g, cx - 4, 9, 2, 1, '#7cba5f'); px(g, cx + 3, 8, 2, 1, '#7cba5f');
      const cy = 5;
      const petals = [[-2, 0], [2, 0], [0, -2], [-2, -2], [2, -2], [-1, 2], [1, 2]];
      // Küçük yaprak kümeleri
      px(g, cx - 3, cy - 1, 2, 2, pal[2]); px(g, cx + 2, cy - 1, 2, 2, pal[2]); px(g, cx - 2, cy - 3, 2, 2, pal[2]);
      px(g, cx - 1, cy + 1, 2, 2, pal[2]); px(g, cx + 1, cy + 1, 2, 2, pal[2]);
      // Taç yapraklar
      px(g, cx - 4, cy - 1, 3, 2, pal[0]); px(g, cx + 2, cy - 1, 3, 2, pal[0]);
      px(g, cx - 1, cy - 4, 2, 3, pal[0]); px(g, cx - 1, cy + 2, 2, 3, pal[0]);
      px(g, cx - 4, cy - 3, 2, 2, pal[1]); px(g, cx + 3, cy - 3, 2, 2, pal[1]);
      px(g, cx - 2, cy - 2, 2, 2, pal[1]); px(g, cx + 1, cy - 2, 2, 2, pal[1]);
      px(g, cx - 2, cy, 4, 3, pal[0]); px(g, cx - 1, cy + 1, 2, 2, '#f5c542'); px(g, cx, cy + 1, 1, 1, '#fff1a6');
    });
  }
  function makeFern(rng) {
    return createCanvas(23, 14, (g) => {
      ellipseShadow(g, 11, 12, 8, 2, 0.18);
      for (let i = 0; i < 5; i++) {
        const ang = (-0.9 + i * 0.45);
        const len = 8 + rng() * 4;
        const x1 = 11 + Math.sin(ang) * len, y1 = 12 - Math.cos(ang) * len * 0.95;
        pxLine(g, 11, 12, x1, y1, '#1c3d25', 3); pxLine(g, 11, 12, x1, y1, i % 2 ? '#4f8f46' : '#3e7a40', 1);
        for (let k = 1; k < 4; k++) {
          const t = k / 4, lx = lerp(11, x1, t), ly = lerp(12, y1, t);
          px(g, lx - 2, ly, 2, 1, '#6cab55'); px(g, lx + 1, ly - 1, 2, 1, '#6cab55');
        }
      }
    });
  }
  function makeMushroom(red) {
    return createCanvas(12, 12, (g) => {
      ellipseShadow(g, 6, 10, 4, 1.5, 0.2);
      px(g, 4, 6, 4, 5, '#3a2b1c'); px(g, 5, 6, 2, 4, '#e7d7b6');
      px(g, 2, 3, 8, 4, '#3b2019'); px(g, 3, 2, 6, 2, red ? '#d24a3d' : '#b07a3d'); px(g, 2, 5, 8, 2, red ? '#b3352e' : '#8f5d2c');
      px(g, 4, 3, 2, 1, '#ffe8d2'); px(g, 7, 4, 1, 1, '#ffe8d2'); px(g, 5, 5, 1, 1, '#ffd1b8');
    });
  }
  function makeLilypad(withFlower) {
    return createCanvas(17, 10, (g) => {
      px(g, 3, 3, 11, 5, '#174a38'); px(g, 4, 2, 9, 7, '#2f7a52'); px(g, 5, 3, 6, 4, '#48a066');
      px(g, 2, 5, 4, 2, '#1f6146'); px(g, 7, 3, 2, 2, '#317a53');
      px(g, 4, 4, 3, 1, '#83c67d'); px(g, 9, 5, 1, 1, '#9ad48d');
      if (withFlower) { px(g, 8, 1, 3, 3, '#e77fa4'); px(g, 9, 0, 2, 1, '#ffd0e0'); px(g, 9, 2, 1, 1, '#ffe78a'); }
    });
  }
  function makeCattail() {
    return createCanvas(18, 26, (g) => {
      ellipseShadow(g, 9, 24, 6, 2, 0.2);
      pxLine(g, 6, 24, 5, 8, '#21442b', 3); pxLine(g, 6, 24, 5, 8, '#4c8a48', 1);
      pxLine(g, 10, 24, 11, 5, '#21442b', 3); pxLine(g, 10, 24, 11, 5, '#63a154', 1);
      pxLine(g, 13, 24, 15, 15, '#3f7a40', 2);
      px(g, 4, 4, 3, 6, '#3a2716'); px(g, 4, 5, 2, 4, '#7a5630'); px(g, 10, 1, 3, 6, '#3a2716'); px(g, 10, 2, 2, 4, '#8a6237');
    });
  }

  // ---------- Kulübe, yapılar ve dekor sprite'ları ----------
  function makeCabin() {
    const W = 116, H = 112, cx = 58, base = 106;
    return createCanvas(W, H, (g) => {
      ellipseShadow(g, 58, 101, 48, 9, 0.34);
      // Baca (çatının arkasında kalacak şekilde önce çizilir)
      px(g, 76, 20, 14, 34, '#1d1a17');
      for (let i = 0; i < 5; i++) {
        px(g, 78, 23 + i * 5, 5, 4, i % 2 ? '#6d747b' : '#838a8f'); px(g, 84, 23 + i * 5, 4, 4, i % 2 ? '#555d64' : '#6b7278');
        px(g, 78, 23 + i * 5, 5, 1, '#a3a9ab');
      }
      px(g, 74, 16, 18, 5, '#1d1a17'); px(g, 76, 17, 14, 3, '#7c8388'); px(g, 76, 17, 14, 1, '#b1b6b5');
      // Taş temel
      px(g, 20, 93, 76, 10, '#141312');
      for (let i = 0; i < 9; i++) { const sx = 22 + i * 8; px(g, sx, 95 + (i % 2), 7, 5, i % 2 ? '#626b73' : '#778088'); px(g, sx, 95 + (i % 2), 6, 1, '#9ba3a7'); }
      px(g, 24, 98, 68, 2, '#4e565d');
      // Ahşap duvarlar (yatay kütükler)
      px(g, 24, 52, 68, 45, '#1b130e');
      for (let i = 0; i < 8; i++) {
        const y = 54 + i * 5;
        px(g, 26, y, 64, 5, i % 2 ? '#7b5230' : '#8b5e37');
        px(g, 26, y, 64, 1, i % 2 ? '#a57446' : '#b07c4a');
        px(g, 26, y + 4, 64, 1, '#5a3a20');
        for (let k = 0; k < 5; k++) px(g, 31 + k * 13 + (i % 2) * 3, y + 2, 3, 1, '#684425');
        px(g, 23, y + 1, 4, 4, '#2a1b11'); px(g, 24, y + 1, 2, 3, '#a3703f');
        px(g, 89, y + 1, 4, 4, '#2a1b11'); px(g, 90, y + 1, 2, 3, '#8e6037');
      }
      // Çatı (kalın kiremit katmanları)
      const apexY = 8, slope = 1.0;
      for (let y = apexY; y <= 63; y++) {
        const half = Math.round((y - apexY) * slope + 3);
        px(g, cx - half - 2, y, half * 2 + 5, 1, '#1a130e');
      }
      const roofCols = ['#5d3e25', '#6b482b', '#775132', '#624128'];
      for (let y = apexY + 2; y <= 61; y++) {
        const half = Math.round((y - apexY) * slope + 1);
        const band = Math.floor((y - apexY - 2) / 6);
        for (let x = cx - half + 1; x <= cx + half - 1; x++) {
          let col = roofCols[band % 4];
          const seam = ((x - cx + (band % 2) * 4 + 80) % 8) === 0;
          if (seam) col = '#4a301d';
          if ((y - apexY - 2) % 6 === 0) col = band % 2 ? '#866039' : '#7c5834';
          if ((y - apexY - 2) % 6 === 5) col = '#452c1b';
          px(g, x, y, 1, 1, col);
        }
      }
      // Çatı sol üst ışık vurguları
      for (let y = 14; y <= 56; y += 6) {
        const half = Math.round((y - apexY) + 1);
        px(g, cx - half + 4, y, 9, 1, '#9a7347'); px(g, cx - half + 6, y + 1, 4, 1, '#87613b');
        px(g, cx + half - 12, y + 2, 6, 1, '#52351f');
      }
      // Saçak kirişi
      px(g, 3, 59, 110, 5, '#1a130e'); px(g, 5, 60, 106, 2, '#8d633b'); px(g, 5, 60, 106, 1, '#b0824f');
      px(g, 5, 63, 106, 1, '#4c311d');
      for (let i = 0; i < 13; i++) px(g, 10 + i * 8, 60, 3, 3, '#5a3b22');
      // Mahya kirişi
      px(g, 54, 6, 9, 4, '#1a130e'); px(g, 55, 7, 7, 2, '#9a6d40');
      // Tavan arası yuvarlak penceresi
      px(g, 53, 37, 11, 11, '#1b130e'); px(g, 55, 39, 7, 7, '#f2b94f'); px(g, 56, 39, 5, 2, '#ffe58a');
      px(g, 58, 39, 2, 7, '#4a2f1a'); px(g, 55, 42, 7, 2, '#4a2f1a'); px(g, 56, 43, 2, 2, '#fff0a8');
      // Pencereler (sıcak ışıklı)
      for (const wx of [32, 70]) {
        px(g, wx - 3, 63, 20, 19, '#1b130e');
        px(g, wx - 1, 65, 16, 15, '#5a3a22');
        px(g, wx, 66, 14, 13, '#f6c14f');
        px(g, wx + 1, 67, 5, 5, '#ffe58c'); px(g, wx + 8, 67, 5, 5, '#ffd972');
        px(g, wx + 1, 73, 5, 5, '#f4b147'); px(g, wx + 8, 73, 5, 5, '#ffd56b');
        px(g, wx + 6, 66, 2, 13, '#4a2f1a'); px(g, wx, 71, 14, 2, '#4a2f1a');
        px(g, wx - 1, 80, 16, 3, '#1b130e'); px(g, wx, 80, 14, 1, '#8f6038');
        // Yeşil panjur ve çiçek kutusu
        px(g, wx - 6, 65, 4, 14, '#24483b'); px(g, wx - 5, 66, 1, 12, '#3e6d55');
        px(g, wx + 14, 65, 4, 14, '#1d3a31'); px(g, wx + 15, 66, 1, 12, '#345c49');
        px(g, wx - 1, 82, 16, 4, '#3c2a1a'); px(g, wx, 82, 14, 2, '#6a4a2e');
        const fcols = ['#f28aa8', '#ffd24f', '#f5f0dc', '#ffd24f', '#f28aa8'];
        for (let f = 0; f < 5; f++) { px(g, wx + 1 + f * 3, 80, 2, 2, fcols[f]); px(g, wx + 1 + f * 3, 81, 1, 2, '#3f7a3c'); }
      }
      // Kemerli kapı
      px(g, 49, 62, 18, 36, '#1b130e'); px(g, 51, 64, 14, 32, '#6d4527');
      for (let i = 0; i < 3; i++) { px(g, 52 + i * 5, 65, 4, 31, i % 2 ? '#80522f' : '#754a29'); px(g, 52 + i * 5, 65, 1, 31, '#9a673c'); }
      px(g, 55, 96, 6, 2, '#2a1b11');
      px(g, 51, 70, 14, 2, '#2a1b11'); px(g, 51, 88, 14, 2, '#2a1b11');
      px(g, 61, 79, 2, 3, '#f2c451'); px(g, 61, 79, 1, 1, '#fff0a8');
      px(g, 53, 63, 10, 2, '#8d5f38'); px(g, 55, 62, 6, 2, '#a06e40');
      // Sundurma basamağı
      px(g, 45, 97, 26, 7, '#1b130e'); px(g, 47, 98, 22, 3, '#a89274'); px(g, 47, 101, 22, 2, '#74634e');
      px(g, 47, 98, 22, 1, '#c2ad8d');
      // Kapı yanı feneri
      px(g, 68, 66, 2, 6, '#1b130e'); px(g, 66, 71, 6, 8, '#1b130e'); px(g, 67, 72, 4, 5, '#ffd66e'); px(g, 68, 73, 2, 2, '#fff3b2');
    });
  }

  function makeChest() {
    return createCanvas(28, 24, (g) => {
      ellipseShadow(g, 14, 21, 11, 3, 0.26);
      px(g, 3, 7, 22, 14, '#1b130d'); px(g, 4, 8, 20, 12, '#7c4b2a'); px(g, 4, 8, 20, 5, '#996137');
      px(g, 4, 12, 20, 2, '#4f301c'); px(g, 4, 8, 20, 1, '#b67c49');
      px(g, 8, 8, 3, 12, '#3a2a1e'); px(g, 17, 8, 3, 12, '#2f2219'); px(g, 8, 8, 1, 12, '#7a6b5a'); px(g, 17, 8, 1, 12, '#65584a');
      px(g, 12, 11, 4, 5, '#1b130d'); px(g, 13, 12, 2, 3, '#e9bb4f'); px(g, 13, 12, 1, 1, '#fff0a6'); px(g, 13, 14, 2, 1, '#9a742a');
      px(g, 4, 18, 20, 2, '#5e391f');
    });
  }
  function makeBarrel() {
    return createCanvas(20, 26, (g) => {
      ellipseShadow(g, 10, 23, 8, 2.5, 0.26);
      px(g, 3, 4, 14, 20, '#1b130d'); px(g, 4, 5, 12, 18, '#7f512e'); px(g, 4, 5, 4, 18, '#9e673b');
      px(g, 9, 5, 1, 18, '#5a391f'); px(g, 14, 5, 2, 18, '#664123');
      px(g, 3, 3, 14, 3, '#2a1b11'); px(g, 5, 3, 10, 2, '#a06c3f');
      px(g, 3, 8, 14, 2, '#2f3134'); px(g, 3, 18, 14, 2, '#2f3134'); px(g, 5, 8, 3, 1, '#7f8588');
      px(g, 8, 2, 4, 3, '#1b130d');
    });
  }
  function makeCrate() {
    return createCanvas(22, 24, (g) => {
      ellipseShadow(g, 11, 21, 9, 3, 0.25);
      px(g, 3, 4, 16, 18, '#1b130d'); px(g, 4, 5, 14, 16, '#93643a'); px(g, 4, 5, 14, 2, '#b7824e');
      pxLine(g, 5, 19, 17, 6, '#6b4829', 2); px(g, 6, 6, 10, 14, '#7d5532');
      pxLine(g, 5, 6, 17, 19, '#a27043', 2); px(g, 4, 4, 14, 2, '#1b130d'); px(g, 4, 20, 14, 2, '#1b130d');
      px(g, 4, 7, 2, 12, '#c08a54'); px(g, 16, 7, 2, 12, '#5e3e23');
    });
  }
  function makeBench() {
    return createCanvas(38, 19, (g) => {
      ellipseShadow(g, 19, 16, 16, 3, 0.25);
      px(g, 2, 5, 34, 4, '#1b130d'); px(g, 3, 6, 32, 2, '#9b693c'); px(g, 3, 12, 32, 5, '#1b130d');
      px(g, 4, 13, 30, 2, '#b07a48'); px(g, 4, 15, 30, 1, '#6f4a2b');
      px(g, 6, 8, 4, 3, '#3a2819'); px(g, 28, 8, 4, 3, '#3a2819'); px(g, 5, 16, 4, 2, '#1b130d'); px(g, 29, 16, 4, 2, '#1b130d');
    });
  }
  function makeFence(vertical) {
    if (!vertical) {
      return createCanvas(36, 25, (g) => {
        ellipseShadow(g, 18, 22, 15, 3, 0.24);
        px(g, 2, 10, 32, 3, '#1b130d'); px(g, 2, 11, 32, 1, '#9a6a3e');
        px(g, 2, 16, 32, 3, '#1b130d'); px(g, 2, 17, 32, 1, '#845830');
        for (const x of [5, 16, 27]) { px(g, x, 5, 5, 18, '#1b130d'); px(g, x + 1, 6, 3, 16, '#8a5c35'); px(g, x + 1, 6, 1, 15, '#b17d4b'); px(g, x + 1, 5, 3, 2, '#c99661'); }
      });
    }
    return createCanvas(14, 36, (g) => {
      ellipseShadow(g, 7, 33, 5, 2, 0.22);
      px(g, 5, 4, 4, 30, '#1b130d'); px(g, 3, 8, 8, 3, '#1b130d'); px(g, 4, 9, 6, 1, '#996a3e');
      px(g, 6, 5, 2, 28, '#8a5c35'); px(g, 6, 5, 1, 27, '#b17d4b'); px(g, 6, 3, 2, 2, '#c99661');
      px(g, 3, 20, 8, 2, '#1b130d'); px(g, 4, 20, 6, 1, '#80552f');
    });
  }
  function makeGarden() {
    return createCanvas(44, 32, (g) => {
      ellipseShadow(g, 22, 28, 20, 4, 0.24);
      px(g, 2, 6, 40, 23, '#1b130d'); px(g, 3, 7, 38, 5, '#8f6239'); px(g, 3, 24, 38, 4, '#6d482a'); px(g, 3, 7, 38, 1, '#b7824e');
      px(g, 4, 12, 36, 12, '#3a2616');
      for (let r = 0; r < 3; r++) {
        px(g, 5, 13 + r * 4, 34, 2, '#51351f'); px(g, 5, 13 + r * 4, 34, 1, '#2d1d11');
        for (let c = 0; c < 6; c++) {
          const sx = 7 + c * 5.7 + (r % 2) * 2, sy = 11 + r * 4;
          const kind = (r * 6 + c) % 4;
          px(g, sx, sy, 1, 3, '#3d7a3d'); px(g, sx - 1, sy, 2, 2, '#6fb356'); px(g, sx + 1, sy + 1, 2, 1, '#8ecb66');
          if (kind === 0) { px(g, sx - 1, sy + 3, 3, 2, '#e08a3a'); px(g, sx - 1, sy + 3, 2, 1, '#ffb35c'); px(g, sx, sy + 2, 1, 2, '#4a8b44'); }
          else if (kind === 1) { px(g, sx - 1, sy + 2, 3, 3, '#e6d8a8'); px(g, sx, sy + 2, 1, 3, '#f6edcc'); px(g, sx - 1, sy + 2, 1, 1, '#6cae50'); }
          else if (kind === 2) { px(g, sx - 1, sy - 1, 3, 3, '#f0c14b'); px(g, sx, sy - 2, 1, 1, '#ffe58a'); }
        }
      }
      for (const x of [2, 38]) { px(g, x, 2, 4, 28, '#1b130d'); px(g, x + 1, 3, 2, 26, '#8f6239'); px(g, x + 1, 3, 1, 25, '#b7824e'); px(g, x, 2, 4, 2, '#c99661'); }
      px(g, 2, 4, 40, 3, '#1b130d'); px(g, 3, 5, 38, 1, '#9e6b3e');
    });
  }
  function makeSign() {
    return createCanvas(26, 30, (g) => {
      ellipseShadow(g, 13, 27, 6, 2.5, 0.24);
      px(g, 11, 10, 4, 19, '#2a1b11'); px(g, 12, 11, 2, 17, '#8a5c35'); px(g, 12, 11, 1, 17, '#b17d4b');
      px(g, 2, 4, 22, 13, '#1b130d'); px(g, 3, 5, 20, 11, '#9a693c'); px(g, 3, 5, 20, 2, '#bd8853'); px(g, 3, 14, 20, 2, '#6c4729');
      px(g, 5, 8, 13, 2, '#3d2918'); px(g, 5, 11, 9, 1, '#3d2918'); px(g, 17, 10, 4, 3, '#6b4527');
      px(g, 4, 6, 3, 2, '#5b9a48');
    });
  }
  function makeStandingStone(rng, seed) {
    const pal = ['#3f4a50', '#55626a', '#6e7c84', '#8e9a9f', '#b3bcbc'];
    return createCanvas(30, 50, (g) => {
      ellipseShadow(g, 15, 47, 11, 3.5, 0.28);
      for (const [r, col] of [[0, '#1a1f23'], [1, pal[0]]]) {
        for (let y = 5; y <= 45; y++) {
          const t = (y - 5) / 40;
          const half = (r ? 8.5 : 10.5) * Math.sin(Math.min(1, t * 1.15 + 0.15) * Math.PI * 0.82) * (1 - 0.18 * t) + 1;
          const cx = 15 + (rng() - 0.5) * 0.5;
          for (let x = Math.floor(cx - half); x <= Math.ceil(cx + half); x++) {
            if (Math.abs(x + 0.5 - cx) > half) continue;
            if (r === 0) { px(g, x, y, 1, 1, col); continue; }
            const t2 = 0.55 - ((x - cx) / 9) * 0.33 - (t - 0.5) * 0.16 + (hash2(x, y, seed) - 0.5) * 0.28;
            px(g, x, y, 1, 1, pal[t2 > 0.7 ? 4 : t2 > 0.56 ? 3 : t2 > 0.42 ? 2 : t2 > 0.28 ? 1 : 0]);
          }
        }
      }
      // Oyma rün ve yosun
      px(g, 14, 14, 2, 8, '#2e4c45'); pxLine(g, 10, 20, 15, 24, '#2e4c45', 2); pxLine(g, 20, 20, 15, 24, '#2e4c45', 2);
      px(g, 15, 26, 2, 6, '#2e4c45'); pxLine(g, 13, 31, 19, 35, '#375c50', 2);
      px(g, 7, 36, 5, 8, '#47753e'); px(g, 8, 37, 2, 6, '#6ca354'); px(g, 20, 41, 5, 4, '#3d693a');
      px(g, 11, 8, 2, 1, '#c9d1cf');
    });
  }
  function makeShelter() {
    return createCanvas(74, 62, (g) => {
      ellipseShadow(g, 37, 57, 29, 6, 0.3);
      const ax = 37, ay = 7, lbx = 9, lby = 55, rbx = 66, rby = 54;
      // İç koyu alan
      for (let y = ay + 2; y <= 55; y++) {
        const t = (y - ay) / 47;
        const lx = ax - (ax - lbx) * t, rx = ax + (rbx - ax) * t;
        px(g, lx, y, rx - lx, 1, '#1a130e');
      }
      // Arka destek direği
      px(g, 50, 13, 4, 42, '#2a1b11'); px(g, 51, 14, 2, 40, '#8d6038');
      // Sazdan örtü (sol yamaç)
      for (let y = ay + 1; y <= 47; y++) {
        const t = (y - ay) / 47;
        const lx = ax - (ax - lbx) * t;
        const edge = ax + 2 - (y % 7 < 3 ? 3 : 0) - (y - ay) * 0.06;
        for (let x = Math.floor(lx); x <= edge; x++) {
          const row = Math.floor((y - ay) / 5);
          let col = row % 2 ? '#d3ad66' : '#bb9152';
          if ((y - ay) % 5 === 0) col = '#8d6a3c';
          if ((x + row * 3) % 6 === 0) col = '#e6c781';
          if (y - ay > (47 * 0.6)) col = row % 2 ? '#9f7a44' : '#8a6738';
          px(g, x, y, 1, 1, col);
        }
      }
      // Sağ yamaç: koyu yeşil branda
      for (let y = ay + 2; y <= 46; y++) {
        const t = (y - ay) / 47;
        const rx = ax + (rbx - ax) * t;
        const start = ax + 2 + (y % 6 < 3 ? 2 : 0);
        for (let x = Math.ceil(start); x <= rx; x++) {
          const row = Math.floor((y - ay) / 6);
          let col = row % 2 ? '#3f6146' : '#34533c';
          if ((x + row) % 5 === 0) col = '#4f7654';
          if ((y - ay) % 6 === 0) col = '#253d2d';
          px(g, x, y, 1, 1, col);
        }
      }
      // Karkas kütükleri (kontur + dolgu)
      const beam = (x0, y0, x1, y1, c1, c2) => { pxLine(g, x0, y0, x1, y1, '#1b130e', 6); pxLine(g, x0, y0, x1, y1, c1, 3); pxLine(g, x0 - 1, y0 - 1, x1 - 1, y1 - 1, c2, 1); };
      beam(ax, ay, lbx, lby, '#8a5c35', '#b88451');
      beam(ax, ay, rbx, rby, '#7b5230', '#a57544');
      beam(ax - 1, ay - 1, ax + 1, 12, '#9a6a3c', '#c3905b');
      // Bağlantı ipleri
      px(g, 20, 29, 5, 3, '#d9c49a'); px(g, 21, 30, 3, 1, '#7a5b37'); px(g, 52, 29, 5, 3, '#d9c49a'); px(g, 53, 30, 3, 1, '#7a5b37');
      // İçeride yatak rulosu ve tencere
      px(g, 35, 48, 20, 7, '#1b130e'); px(g, 36, 49, 18, 5, '#b45645'); px(g, 37, 49, 16, 2, '#d87c62'); px(g, 42, 49, 2, 5, '#e6cfa8'); px(g, 50, 49, 2, 5, '#e6cfa8');
      px(g, 58, 48, 5, 5, '#1b130e'); px(g, 59, 47, 3, 2, '#5b5f62'); px(g, 59, 49, 3, 3, '#393b3d');
      px(g, 10, 55, 16, 2, '#2a1b11'); px(g, 61, 54, 8, 2, '#2a1b11');
    });
  }

  // ---------- Kamp ateşi sprite'ları ----------
  function makeCampfireBase() {
    return createCanvas(42, 31, (g) => {
      ellipseShadow(g, 21, 27, 16, 5, 0.3);
      px(g, 8, 23, 26, 3, '#120f0c');
      // Arka taşlar
      const stones = [[9, 20], [15, 17], [22, 16], [29, 18], [34, 21], [12, 24], [19, 25], [27, 25], [33, 24], [16, 22], [26, 21]];
      stones.forEach(([sx, sy], i) => {
        px(g, sx - 3, sy - 2, 7, 5, '#171a1d'); px(g, sx - 2, sy - 1, 5, 3, i % 2 ? '#747e86' : '#626c75');
        px(g, sx - 2, sy - 1, 4, 1, '#a1abb0'); px(g, sx + 1, sy + 1, 2, 1, '#414950');
      });
      // İç kısım kül
      px(g, 12, 21, 18, 5, '#1f1712'); px(g, 14, 22, 14, 3, '#34241a'); px(g, 16, 23, 4, 2, '#59402d');
      // Çapraz odunlar
      pxLine(g, 10, 23, 31, 16, '#1b120c', 5); pxLine(g, 10, 23, 31, 16, '#7b4b29', 3); pxLine(g, 11, 22, 30, 16, '#a56e3f', 1);
      pxLine(g, 32, 24, 11, 16, '#1b120c', 5); pxLine(g, 32, 24, 11, 16, '#6a4125', 3); pxLine(g, 31, 23, 12, 16, '#8d5c36', 1);
      px(g, 10, 22, 3, 3, '#c89a62'); px(g, 30, 21, 3, 3, '#c89a62');
    });
  }
  function drawFlameTongue(g, cx, baseY, h, halfW, phase, colors) {
    for (let li = 0; li < colors.length; li++) {
      const frac = [1, 0.78, 0.55, 0.32][li];
      const lh = h * frac, lw = halfW * [1, 0.7, 0.46, 0.24][li];
      for (let i = 0; i < lh; i++) {
        const t = i / Math.max(1, lh - 1);
        const half = lw * Math.pow(1 - t, 0.68) * (0.58 + 0.42 * Math.min(1, (t + 0.22) * 1.8));
        const cxx = cx + Math.sin(phase + t * 3.4) * (2.6 * t + 0.3);
        const x0 = Math.round(cxx - half), y = Math.round(baseY - lh + i);
        px(g, x0, y, Math.max(1, Math.round(half * 2)), 1, colors[li]);
      }
    }
  }
  function makeFireFrame(f, total) {
    return createCanvas(42, 40, (g) => {
      const phase = (f / total) * Math.PI * 2;
      const outer = ['#e14e1e', '#ff8f2d', '#ffd35c', '#fff3b0'];
      // Yan alev dilleri
      drawFlameTongue(g, 13 + Math.sin(phase) * 1.4, 34, 19 + Math.sin(phase * 2) * 3, 5.2, phase * 1.4 + 1.2, outer);
      drawFlameTongue(g, 29 + Math.cos(phase * 1.2) * 1.3, 34, 17 + Math.cos(phase * 2 + 1) * 3, 4.8, phase * 1.6 + 2.5, outer);
      // Ana alev
      drawFlameTongue(g, 21 + Math.sin(phase * 0.8) * 1.1, 35, 28 + Math.sin(phase + 0.7) * 2.5, 9.2, phase + 0.4, outer);
      // Kor parıltısı
      px(g, 18 + (f % 2), 33, 2, 2, '#fff8d4'); px(g, 21 - (f % 2), 34, 3, 2, '#ffe16e');
      px(g, 15, 22 + (f % 3), 1, 1, '#ffb347'); px(g, 26, 18 + ((f + 1) % 3), 1, 1, '#ffd35c');
    });
  }

  // ---------- Tüm sprite'ları kuran fonksiyon ----------
  const Sprites = {
    player: { down: [], up: [], left: [], right: [] },
    world: {}, decor: {}, stalker: [], brute: [], fireFrames: [], built: false
  };
  function buildSprites() {
    if (Sprites.built) return;
    // Oyuncu
    for (const dir of ['down', 'up', 'right']) Sprites.player[dir] = buildPlayerFrames(dir);
    Sprites.player.left = Sprites.player.right.map(flipCanvas);
    // Doğal kaynaklar
    Sprites.world.oak = [0, 1, 2].map((i) => makeOak(mulberry32(1100 + i * 53), 410 + i * 17));
    Sprites.world.ancient_tree = [makeOak(mulberry32(7701), 901, true)];
    Sprites.world.pine = [0, 1, 2].map((i) => makePine(mulberry32(1300 + i * 67), i));
    Sprites.world.birch = [0, 1].map((i) => makeBirch(mulberry32(1500 + i * 71), 520 + i * 19));
    Sprites.world.rock = [0, 1, 2].map((i) => makeRock(mulberry32(1700 + i * 41), 610 + i * 23));
    Sprites.world.gold_rock = [0, 1].map((i) => makeOreRock(mulberry32(1720 + i * 43), 640 + i * 37, 'gold'));
    Sprites.world.diamond_rock = [0, 1].map((i) => makeOreRock(mulberry32(1740 + i * 47), 680 + i * 41, 'diamond'));
    Sprites.world.bush = [0, 1].map((i) => makeBush(mulberry32(1900 + i * 47), 700 + i * 29, true));
    Sprites.world.bush_bare = [0, 1].map((i) => makeBush(mulberry32(1900 + i * 47), 740 + i * 29, false));
    Sprites.world.fiber = [0, 1, 2].map((i) => makeFiber(mulberry32(2100 + i * 31)));
    Sprites.world.branch = [0, 1].map((i) => makeBranch(mulberry32(2300 + i * 37)));
    Sprites.world.log = [makeLog(mulberry32(2500))];
    Sprites.world.stump = [makeStump(mulberry32(2600), 11), makeStump(mulberry32(2650), 12)];
    Sprites.world.pebbles = [makePebbles()];
    // Dekorlar
    Sprites.world.flower_white = [makeFlower(FLOWER_PALS.white, 0), makeFlower(FLOWER_PALS.white, 1)];
    Sprites.world.flower_yellow = [makeFlower(FLOWER_PALS.yellow, 0), makeFlower(FLOWER_PALS.yellow, 1)];
    Sprites.world.flower_purple = [makeFlower(FLOWER_PALS.purple, 0), makeFlower(FLOWER_PALS.purple, 1)];
    Sprites.world.flower_pink = [makeFlower(FLOWER_PALS.pink, 0), makeFlower(FLOWER_PALS.pink, 1)];
    Sprites.world.flower_blue = [makeFlower(FLOWER_PALS.blue, 0), makeFlower(FLOWER_PALS.blue, 1)];
    Sprites.world.flower_red = [makeFlower(FLOWER_PALS.red, 0), makeFlower(FLOWER_PALS.red, 1)];
    Sprites.world.fern = [0, 1, 2].map((i) => makeFern(mulberry32(2800 + i * 43)));
    Sprites.world.mushroom = [makeMushroom(true), makeMushroom(false)];
    Sprites.world.lilypad = [makeLilypad(false), makeLilypad(true)];
    Sprites.world.lilypad_flower = [makeLilypad(true)];
    Sprites.world.cattail = [makeCattail()];
    Sprites.world.pebble_decor = [makePebbles()];
    Sprites.world.chest = [makeChest()];
    Sprites.world.barrel = [makeBarrel()];
    Sprites.world.crate = [makeCrate()];
    Sprites.world.bench = [makeBench()];
    Sprites.world.fence_h = [makeFence(false)];
    Sprites.world.fence_v = [makeFence(true)];
    Sprites.world.garden = [makeGarden()];
    Sprites.world.sign = [makeSign()];
    Sprites.world.stone_stand = [0, 1, 2].map((i) => makeStandingStone(mulberry32(3100 + i * 59), 800 + i * 31));
    Sprites.world.cabin = [makeCabin()];
    Sprites.world.shelter = [makeShelter()];
    Sprites.fireBase = makeCampfireBase();
    Sprites.fireFrames = Array.from({ length: 6 }, (_, f) => makeFireFrame(f, 6));
    // Yaratıklar: normal ve iri varyant
    const base = buildStalkerFrames();
    Sprites.stalker = base;
    Sprites.brute = base.map((c) => createCanvas(c.width, c.height, (g) => {
      // Paleti değiştirmek yerine koyu kızıl bir ton katmanı + daha iri ölçek kullanılır
      g.drawImage(c, 0, 0);
      g.globalCompositeOperation = 'source-atop';
      g.fillStyle = 'rgba(140, 40, 45, 0.24)'; g.fillRect(0, 0, c.width, c.height);
      const eye = c.getContext('2d');
    }));
    Sprites.built = true;
  }

  // ======================================================================
  // 4) DÜNYA ÜRETİMİ — Tohumlu orman, göller, yollar, kaynaklar, çarpışma
  // ======================================================================
  const N = MAP_TILES;
  const CLEAR_X = 77.0, CLEAR_Y = 71.5;              // Bekçi Açıklığı (karo)
  const SPAWN_POS = { x: 1186, y: 1184 };            // Oyuncunun doğduğu nokta (dünya px)
  const CABIN_POS = { x: 1294, y: 1104 };
  const STARTER_FIRE_POS = { x: 1226, y: 1160 };
  const CLEAR_WORLD = { x: CLEAR_X * TILE, y: CLEAR_Y * TILE };

  // Göller: eğri büğrü kıyılar için elips + gürültü bozulması
  const WATER_BODIES = [
    { name: 'Büyük Göl', x: 61.0, y: 77.2, rx: 10.6, ry: 7.6, amp: 0.34, seed: 11 },
    { name: 'Sazlık Göleti', x: 101.5, y: 40.0, rx: 5.8, ry: 4.4, amp: 0.3, seed: 23 },
    { name: 'Yeşil Göl', x: 37.5, y: 104.0, rx: 8.0, ry: 5.6, amp: 0.32, seed: 37 },
    { name: 'Küçük Gölet', x: 117.5, y: 113.0, rx: 3.8, ry: 3.1, amp: 0.26, seed: 41 },
    { name: 'Kuzey Göleti', x: 27.0, y: 23.0, rx: 4.6, ry: 3.6, amp: 0.28, seed: 53 }
  ];
  const REGION_DEFS = [
    { name: 'Bekçi Açıklığı', x: 1232, y: 1120, r: 220 },
    { name: 'Kadim Ağaç', x: 96.6 * 16, y: 90.6 * 16, r: 150 },
    { name: 'Taş Çember', x: 45 * 16, y: 37 * 16, r: 150 },
    { name: 'Sazlık Göleti', x: 101.5 * 16, y: 40 * 16, r: 140 },
    { name: 'Yeşil Göl', x: 37.5 * 16, y: 104 * 16, r: 150 },
    { name: 'Büyük Göl', x: 61 * 16, y: 77 * 16, r: 190 }
  ];

  const idxOf = (tx, ty) => ty * N + tx;
  const inTiles = (tx, ty) => tx >= 0 && ty >= 0 && tx < N && ty < N;

  /** Noktanın karo koordinatındaki su durumunu döndürür. */
  function waterAtPx(world, x, y) {
    const tx = Math.floor(x / TILE), ty = Math.floor(y / TILE);
    if (!inTiles(tx, ty)) return true;
    return world.water[idxOf(tx, ty)] === 1;
  }
  function dirtKeyAt(tx, ty) {
    // Çarpışma / yerleştirme sorguları için arazi türü: 0 çimen, 1 toprak
    return (tx >= 0 && ty >= 0 && tx < N && ty < N) ? 1 : 0;
  }

  /** Gölleri ve su derinliğini hesaplar. */
  function generateWater(world, seed) {
    const { water, depth } = world;
    for (let ty = 0; ty < N; ty++) {
      for (let tx = 0; tx < N; tx++) {
        if (tx < 3 || ty < 3 || tx > N - 4 || ty > N - 4) continue;
        // Açıklığın ortası asla su altında kalmaz
        const cdx = (tx + 0.5 - CLEAR_X) / 9.2, cdy = (ty + 0.5 - CLEAR_Y) / 7.0;
        if (cdx * cdx + cdy * cdy < 1) continue;
        for (const b of WATER_BODIES) {
          const dx = (tx + 0.5 - b.x) / b.rx, dy = (ty + 0.5 - b.y) / b.ry;
          let d = Math.sqrt(dx * dx + dy * dy);
          if (d > 1.6) continue;
          const warp = (valueNoise(tx * 0.23 + b.seed, ty * 0.23, seed + b.seed) - 0.5) * b.amp * 1.9
            + (valueNoise(tx * 0.55, ty * 0.55 + b.seed, seed + b.seed + 5) - 0.5) * b.amp * 0.6;
          if (d + warp < 1) { water[idxOf(tx, ty)] = 1; break; }
        }
      }
    }
    // Kıyıdan içeri doğru BFS ile su derinliği (1 = sığ)
    const queue = new Int32Array(N * N);
    let qh = 0, qt = 0;
    for (let ty = 1; ty < N - 1; ty++) {
      for (let tx = 1; tx < N - 1; tx++) {
        const i = idxOf(tx, ty);
        if (!water[i]) continue;
        if (!water[i - 1] || !water[i + 1] || !water[i - N] || !water[i + N]) { depth[i] = 1; queue[qt++] = i; }
      }
    }
    while (qh < qt) {
      const i = queue[qh++];
      const tx = i % N, ty = (i / N) | 0;
      const nd = depth[i] + 1;
      if (nd > 12) continue;
      const nb = [tx > 0 ? i - 1 : -1, tx < N - 1 ? i + 1 : -1, ty > 0 ? i - N : -1, ty < N - 1 ? i + N : -1];
      for (const j of nb) {
        if (j < 0 || !water[j] || depth[j]) continue;
        depth[j] = nd; queue[qt++] = j;
      }
    }
    // Derinliği 1..5 aralığına sıkıştır (çok derin göller aynı koyu tonda kalır)
    for (let i = 0; i < water.length; i++) if (depth[i] > 5) depth[i] = 5;
  }

  /** Hedef karo su ise veya doluysa en yakın kara karosunu bulur. */
  function findLandNear(world, tx, ty, maxR = 14) {
    tx = clamp(Math.round(tx), 3, N - 4); ty = clamp(Math.round(ty), 3, N - 4);
    if (!world.water[idxOf(tx, ty)]) return [tx, ty];
    for (let r = 1; r <= maxR; r++) {
      for (let dy = -r; dy <= r; dy++) {
        for (let dx = -r; dx <= r; dx++) {
          if (Math.max(Math.abs(dx), Math.abs(dy)) !== r) continue;
          const nx = tx + dx, ny = ty + dy;
          if (nx < 3 || ny < 3 || nx > N - 4 || ny > N - 4) continue;
          if (!world.water[idxOf(nx, ny)]) return [nx, ny];
        }
      }
    }
    return [tx, ty];
  }

  /** 8 yönlü A* ile su engelli, mevcut yolları tercih eden rota üretir. */
  function findPath(world, from, to) {
    const [sx, sy] = findLandNear(world, from[0], from[1]);
    const [gx, gy] = findLandNear(world, to[0], to[1]);
    const start = idxOf(sx, sy), goal = idxOf(gx, gy);
    const gScore = new Float32Array(N * N).fill(Infinity);
    const came = new Int32Array(N * N).fill(-1);
    const closed = new Uint8Array(N * N);
    const open = new MinHeap();
    gScore[start] = 0; open.push({ i: start, f: 0 });
    const dirs = [[1, 0, 1], [-1, 0, 1], [0, 1, 1], [0, -1, 1], [1, 1, 1.4142], [1, -1, 1.4142], [-1, 1, 1.4142], [-1, -1, 1.4142]];
    let guard = 0;
    while (open.size && guard++ < 60000) {
      const cur = open.pop();
      if (closed[cur.i]) continue;
      closed[cur.i] = 1;
      if (cur.i === goal) break;
      const cx = cur.i % N, cy = (cur.i / N) | 0;
      for (const [dx, dy, base] of dirs) {
        const nx = cx + dx, ny = cy + dy;
        if (nx < 4 || ny < 4 || nx > N - 5 || ny > N - 5) continue;
        const ni = idxOf(nx, ny);
        if (closed[ni] || world.water[ni]) continue;
        if (dx !== 0 && dy !== 0 && (world.water[idxOf(cx + dx, cy)] || world.water[idxOf(cx, cy + dy)])) continue;
        let mult = 1 + nfbm(nx * 0.12, ny * 0.12, world.seed + 71, 2) * 1.8;
        if (world.path[ni]) mult *= 0.3;
        const ydx = (nx + 0.5 - CLEAR_X) / 11, ydy = (ny + 0.5 - CLEAR_Y) / 8;
        if (ydx * ydx + ydy * ydy < 1) mult *= 0.55;
        const tentative = gScore[cur.i] + base * mult;
        if (tentative < gScore[ni]) {
          gScore[ni] = tentative; came[ni] = cur.i;
          open.push({ i: ni, f: tentative + Math.hypot(nx - gx, ny - gy) * 0.9 });
        }
      }
    }
    const tiles = [];
    let cur = goal, safety = 0;
    if (came[goal] === -1 && goal !== start) return tiles;
    while (cur !== -1 && safety++ < N * N) {
      tiles.push(cur);
      if (cur === start) break;
      cur = came[cur];
    }
    tiles.reverse();
    return tiles;
  }

  /** Rezerve alanı (kaynak yerleşimine kapalı) işaretler. */
  function reserveCircle(world, x, y, r) {
    const tx0 = Math.floor((x - r) / TILE), tx1 = Math.floor((x + r) / TILE);
    const ty0 = Math.floor((y - r) / TILE), ty1 = Math.floor((y + r) / TILE);
    for (let ty = ty0; ty <= ty1; ty++) for (let tx = tx0; tx <= tx1; tx++) {
      if (inTiles(tx, ty)) world.reserved[idxOf(tx, ty)] = 1;
    }
  }
  function reserveTileRadius(world, tx, ty, r) {
    for (let dy = -r; dy <= r; dy++) for (let dx = -r; dx <= r; dx++) {
      const nx = tx + dx, ny = ty + dy;
      if (inTiles(nx, ny)) world.reserved[idxOf(nx, ny)] = 1;
    }
  }

  // ---------- Yol ve arazi maskeleri ----------
  function generatePathsAndDirt(world) {
    // 1) Yollar: kulübe kapısı, göl iskelesi ve simgesel noktalar birbirine bağlanır
    const anc = world.landmarkSeeds[0], stc = world.landmarkSeeds[1];
    const routes = [
      [[80, 73], [69, 77]],
      [[77, 72], [anc.tx, anc.ty + 1]],
      [[77, 71], [stc.tx, stc.ty]],
      [[81, 69], [100, 42]],
      [[76, 73], [39, 103]]
    ];
    for (const [a, b] of routes) {
      const tiles = findPath(world, a, b);
      for (const i of tiles) {
        if (!world.path[i]) world.path[i] = 1;
      }
    }
    // 2) Toprak türü: 0 yok, 1 avlu çekirdek, 2 avlu kenar, 3 yol çekirdek, 4 yol kenar
    const { dirt, path, water, reserved } = world;
    for (let ty = 1; ty < N - 1; ty++) {
      for (let tx = 1; tx < N - 1; tx++) {
        const i = idxOf(tx, ty);
        if (water[i]) continue;
        const ex = (tx + 0.5 - CLEAR_X) / 10.8, ey = (ty + 0.5 - CLEAR_Y) / 7.4;
        const ev = Math.sqrt(ex * ex + ey * ey) + (valueNoise(tx * 0.42, ty * 0.42, world.seed + 17) - 0.5) * 0.24;
        if (ev < 0.8) dirt[i] = 1;
        else if (ev < 1.04) dirt[i] = 2;
      }
    }
    for (let ty = 1; ty < N - 1; ty++) {
      for (let tx = 1; tx < N - 1; tx++) {
        const i = idxOf(tx, ty);
        if (path[i] && dirt[i] !== 1) { dirt[i] = 3; continue; }
        if (dirt[i] !== 0) continue;
        let adj = false;
        for (let dy = -1; dy <= 1 && !adj; dy++) for (let dx = -1; dx <= 1; dx++) {
          const j = idxOf(tx + dx, ty + dy);
          if (path[j]) { adj = true; break; }
        }
        if (adj) dirt[i] = 4;
      }
    }
    // 3) Rezerve alanlar: toprak + yol çevresi
    for (let ty = 0; ty < N; ty++) {
      for (let tx = 0; tx < N; tx++) {
        const i = idxOf(tx, ty);
        if (dirt[i] || path[i]) reserveTileRadius(world, tx, ty, 1);
      }
    }
    // 4) Simgesel noktaların çevresini boşalt
    for (const L of world.landmarkSeeds) reserveCircle(world, L.x, L.y, L.clear);
    reserveCircle(world, CABIN_POS.x, CABIN_POS.y, 74);
  }

  // ---------- Çarpışma kutuları (64px uzamsal kovalar) ----------
  const COLL_CELL = 64;
  function collBoundsOf(e) {
    if (e.kind === 'circle') return [e.x - e.r, e.y - e.r, e.x + e.r, e.y + e.r];
    return [e.x0, e.y0, e.x1, e.y1];
  }
  function addCollider(world, e) {
    const [x0, y0, x1, y1] = collBoundsOf(e);
    const cx0 = Math.floor(x0 / COLL_CELL), cx1 = Math.floor(x1 / COLL_CELL);
    const cy0 = Math.floor(y0 / COLL_CELL), cy1 = Math.floor(y1 / COLL_CELL);
    const cells = [];
    for (let cy = cy0; cy <= cy1; cy++) {
      for (let cx = cx0; cx <= cx1; cx++) {
        const k = cx + ',' + cy;
        let arr = world.buckets.get(k);
        if (!arr) { arr = []; world.buckets.set(k, arr); }
        arr.push(e); cells.push(k);
      }
    }
    e._cells = cells;
  }
  function removeCollider(world, e) {
    if (!e || !e._cells) return;
    for (const k of e._cells) {
      const arr = world.buckets.get(k);
      if (!arr) continue;
      const i = arr.indexOf(e);
      if (i >= 0) arr.splice(i, 1);
    }
    e._cells = null;
  }
  /** Daire (x,y,r) herhangi bir katı nesneyle çakışıyor mu? Çakışan girişi döndürür. */
  function circleHitsColliders(world, x, y, r) {
    const cx0 = Math.floor((x - r) / COLL_CELL), cx1 = Math.floor((x + r) / COLL_CELL);
    const cy0 = Math.floor((y - r) / COLL_CELL), cy1 = Math.floor((y + r) / COLL_CELL);
    for (let cy = cy0; cy <= cy1; cy++) {
      for (let cx = cx0; cx <= cx1; cx++) {
        const arr = world.buckets.get(cx + ',' + cy);
        if (!arr) continue;
        for (let k = 0; k < arr.length; k++) {
          const e = arr[k];
          if (e.node && e.node.depleted) continue;
          if (e.kind === 'circle') {
            const dx = x - e.x, dy = y - e.y, rr = r + e.r;
            if (dx * dx + dy * dy < rr * rr) return e;
          } else {
            const nx = clamp(x, e.x0, e.x1), ny = clamp(y, e.y0, e.y1);
            const dx = x - nx, dy = y - ny;
            if (dx * dx + dy * dy < r * r) return e;
          }
        }
      }
    }
    return null;
  }
  /** Nesne kaba kutusunun herhangi bir noktası suya değiyor mu? */
  function boxTouchesWater(world, x0, y0, x1, y1) {
    const tx0 = Math.floor(x0 / TILE), tx1 = Math.floor(x1 / TILE);
    const ty0 = Math.floor(y0 / TILE), ty1 = Math.floor(y1 / TILE);
    for (let ty = ty0; ty <= ty1; ty++) for (let tx = tx0; tx <= tx1; tx++) {
      if (!inTiles(tx, ty)) return true;
      if (world.water[idxOf(tx, ty)]) return true;
    }
    return false;
  }

  // ---------- 4B) Zemin dokusunun piksel piksel önceden çizilmesi ----------
  const GRASS_RAMP = [[44, 102, 57], [52, 115, 61], [60, 129, 66], [70, 141, 70], [81, 153, 76], [93, 165, 82], [108, 177, 90]];
  const MEADOW_RAMP = [[58, 115, 56], [69, 127, 60], [81, 139, 66], [94, 151, 72], [108, 163, 79], [123, 176, 88], [140, 189, 99]];
  const WATER_RAMP = [
    [[63, 147, 170], [56, 137, 160]], [[52, 132, 157], [47, 123, 148]], [[43, 116, 143], [38, 107, 134]],
    [[36, 101, 130], [31, 93, 122]], [[30, 88, 116], [26, 80, 108]], [[26, 80, 106], [22, 74, 100]]
  ];
  const SAND_RAMP = [[217, 196, 139], [207, 183, 124], [226, 207, 153]];
  const DIRT_YARD_RAMP = [[138, 107, 69], [149, 117, 76], [127, 98, 64], [160, 126, 83]];
  const DIRT_PATH_RAMP = [[162, 130, 90], [173, 140, 98], [148, 118, 82], [181, 148, 104]];

  function renderGround(world) {
    const seed = world.seed, W = WORLD_PX, H = WORLD_PX;
    const { water, depth, dirt } = world;
    const gv = new Float32Array(N * N), gv2 = new Float32Array(N * N);
    for (let ty = 0; ty < N; ty++) for (let tx = 0; tx < N; tx++) {
      const i = idxOf(tx, ty);
      gv[i] = nfbm(tx * 0.085, ty * 0.085, seed + 103, 3);
      gv2[i] = nfbm(tx * 0.05 + 13.7, ty * 0.05 + 4.1, seed + 211, 2);
    }
    const c = createCanvas(W, H);
    const g = c.getContext('2d');
    const img = g.createImageData(W, H);
    const data = img.data;
    const put = (p, c3) => { data[p] = c3[0]; data[p + 1] = c3[1]; data[p + 2] = c3[2]; data[p + 3] = 255; };
    const isWat = (tx, ty) => (tx < 0 || ty < 0 || tx >= N || ty >= N) ? 0 : water[ty * N + tx];
    const isCoreDirt = (tx, ty) => {
      if (tx < 0 || ty < 0 || tx >= N || ty >= N) return false;
      const d = dirt[ty * N + tx]; return d === 1 || d === 3;
    };

    for (let ty = 0; ty < N; ty++) {
      for (let tx = 0; tx < N; tx++) {
        const i = idxOf(tx, ty);
        const w = water[i];
        let g00, g10, g01, g11, meadow, d, coreAdj;
        // Komşu bayrakları (su / çekirdek toprak)
        const wT = isWat(tx, ty - 1), wB = isWat(tx, ty + 1), wL = isWat(tx - 1, ty), wR = isWat(tx + 1, ty);
        const wTL = isWat(tx - 1, ty - 1), wTR = isWat(tx + 1, ty - 1), wBL = isWat(tx - 1, ty + 1), wBR = isWat(tx + 1, ty + 1);
        if (!w) {
          g00 = gv[i]; g10 = gv[tx + 1 < N ? i + 1 : i]; g01 = gv[ty + 1 < N ? i + N : i];
          g11 = gv[(tx + 1 < N ? 1 : 0) + (ty + 1 < N ? i + N : i)];
          meadow = gv2[i] > 0.565;
          d = dirt[i];
          coreAdj = wT || wB || wL || wR || wTL || wTR || wBL || wBR;
        }
        for (let ly = 0; ly < 16; ly++) {
          const y = ty * 16 + ly;
          for (let lx = 0; lx < 16; lx++) {
            const x = tx * 16 + lx;
            const p = (y * W + x) * 4;
            if (w) {
              // ---- Su ----
              const dp = depth[i] || 1;
              const ramp = WATER_RAMP[dp];
              let col = ramp[hash2(x >> 1, y + tx * 3, seed + 31) > 0.5 ? 0 : 1];
              // Kıyı köpüğü
              if (dp === 1) {
                let md = 99;
                if (wT === 0) md = Math.min(md, ly + 1);
                if (wB === 0) md = Math.min(md, 16 - ly);
                if (wL === 0) md = Math.min(md, lx + 1);
                if (wR === 0) md = Math.min(md, 16 - lx);
                if (wTL === 0) md = Math.min(md, Math.hypot(lx + 1, ly + 1));
                if (wTR === 0) md = Math.min(md, Math.hypot(16 - lx, ly + 1));
                if (wBL === 0) md = Math.min(md, Math.hypot(lx + 1, 16 - ly));
                if (wBR === 0) md = Math.min(md, Math.hypot(16 - lx, 16 - ly));
                if (md <= 1.05) col = [206, 238, 232];
                else if (md <= 2.3 + hash2(x, y, seed + 47) * 1.7) col = [150, 213, 215];
              }
              // Akıntı çizgileri ve parıltılar
              if (dp >= 2 && ((y + (((x >> 2) + tx) & 3)) & 7) === 0 && hash2(x >> 2, y, seed + 37) > 0.62) {
                col = ramp[0]; col = [Math.min(255, col[0] + 14), Math.min(255, col[1] + 14), Math.min(255, col[2] + 12)];
              } else if (hash2(x >> 1, (y >> 1) + 7, seed + 43) > 0.994) {
                col = [Math.min(255, ramp[0][0] + 34), Math.min(255, ramp[0][1] + 30), Math.min(255, ramp[0][2] + 26)];
              }
              put(p, col);
              continue;
            }
            // ---- Kara: önce kum, sonra toprak, sonra çimen ----
            if (coreAdj) {
              let md = 99;
              if (wT) md = Math.min(md, ly + 1);
              if (wB) md = Math.min(md, 16 - ly);
              if (wL) md = Math.min(md, lx + 1);
              if (wR) md = Math.min(md, 16 - lx);
              if (wTL) md = Math.min(md, Math.hypot(lx + 1, ly + 1));
              if (wTR) md = Math.min(md, Math.hypot(16 - lx, ly + 1));
              if (wBL) md = Math.min(md, Math.hypot(lx + 1, 16 - ly));
              if (wBR) md = Math.min(md, Math.hypot(16 - lx, 16 - ly));
              if (md < 5.0 + valueNoise(x * 0.26, y * 0.26, seed + 8) * 5.8) {
                let col = SAND_RAMP[Math.floor(hash2(x, y, seed + 51) * 3)];
                if (hash2(x >> 1, y >> 1, seed + 53) > 0.972) col = [168, 158, 130];
                put(p, col);
                continue;
              }
            }
            const u = lx / 16, v = ly / 16;
            let isDirt = false, pathTone = false;
            if (d === 1) { isDirt = true; }
            else if (d === 3) { isDirt = true; pathTone = true; }
            else if (d === 2 || d === 4) {
              let md = 99;
              // Çekirdek toprak komşusuna olan uzaklık
              if (isCoreDirt(tx, ty - 1)) md = Math.min(md, ly + 1);
              if (isCoreDirt(tx, ty + 1)) md = Math.min(md, 16 - ly);
              if (isCoreDirt(tx - 1, ty)) md = Math.min(md, lx + 1);
              if (isCoreDirt(tx + 1, ty)) md = Math.min(md, 16 - lx);
              if (isCoreDirt(tx - 1, ty - 1)) md = Math.min(md, Math.hypot(lx + 1, ly + 1));
              if (isCoreDirt(tx + 1, ty - 1)) md = Math.min(md, Math.hypot(16 - lx, ly + 1));
              if (isCoreDirt(tx - 1, ty + 1)) md = Math.min(md, Math.hypot(lx + 1, 16 - ly));
              if (isCoreDirt(tx + 1, ty + 1)) md = Math.min(md, Math.hypot(16 - lx, 16 - ly));
              if (md < 6.5 + (valueNoise(x * 0.19, y * 0.19, seed + 19) - 0.5) * 12) isDirt = true;
              pathTone = d === 4;
            } else if (coreAdj) {
              let md = 99;
              if (isCoreDirt(tx, ty - 1)) md = Math.min(md, ly + 1);
              if (isCoreDirt(tx, ty + 1)) md = Math.min(md, 16 - ly);
              if (isCoreDirt(tx - 1, ty)) md = Math.min(md, lx + 1);
              if (isCoreDirt(tx + 1, ty)) md = Math.min(md, 16 - lx);
              if (md < 2.4 + (valueNoise(x * 0.2, y * 0.2, seed + 19) - 0.5) * 5.5) { isDirt = true; pathTone = true; }
            }
            if (isDirt) {
              const ramp = pathTone ? DIRT_PATH_RAMP : DIRT_YARD_RAMP;
              const n = valueNoise(x * 0.14, y * 0.14, seed + 61);
              let col = ramp[Math.floor(clamp(n * 0.75 + hash2(x, y, seed + 23) * 0.35, 0, 0.999) * 4)];
              if (hash2(x >> 1, y >> 1, seed + 67) > 0.986) col = [150, 145, 133];
              put(p, col);
              continue;
            }
            // ---- Çimen ----
            const gval = lerp(lerp(g00, g10, u), lerp(g01, g11, u), v) + (hash2(x, y, seed + 12) - 0.5) * 0.075;
            const ramp = meadow ? MEADOW_RAMP : GRASS_RAMP;
            let idx = Math.floor(clamp(gval, 0.001, 0.999) * 7);
            // Küçük yaprak beneği / doku
            const h = hash2(x, y, seed + 13);
            if (h > 0.972) idx = Math.min(6, idx + 1); else if (h < 0.024) idx = Math.max(0, idx - 1);
            put(p, ramp[idx]);
          }
        }
      }
    }
    g.putImageData(img, 0, 0);
    g.imageSmoothingEnabled = false;

    // ---- Çim tutamları, çakıl taşları ve küçük zemin detayları ----
    const rng = mulberry32((seed ^ 0x7f4a7c15) >>> 0);
    const tuftDark = ['#27592f', '#2c6234', '#34703a'];
    const tuftLight = ['#8fce6c', '#7dc061', '#a5da7f'];
    for (let k = 0; k < 5200; k++) {
      const tx = 3 + Math.floor(rng() * (N - 6)), ty = 3 + Math.floor(rng() * (N - 6));
      const i = idxOf(tx, ty);
      if (water[i] || dirt[i]) continue;
      if (isWat(tx, ty - 1) || isWat(tx, ty + 1) || isWat(tx - 1, ty) || isWat(tx + 1, ty) || isWat(tx - 1, ty - 1) || isWat(tx + 1, ty + 1) || isWat(tx - 1, ty + 1) || isWat(tx + 1, ty - 1)) continue;
      const x = tx * 16 + 2 + Math.floor(rng() * 12), y = ty * 16 + 3 + Math.floor(rng() * 11);
      const kind = Math.floor(rng() * 3);
      const dcol = tuftDark[Math.floor(rng() * 3)], lcol = tuftLight[Math.floor(rng() * 3)];
      if (kind === 0) { px(g, x, y, 1, 2, dcol); px(g, x - 1, y - 1, 1, 1, lcol); px(g, x + 1, y - 1, 1, 2, dcol); }
      else if (kind === 1) { px(g, x, y, 1, 3, dcol); px(g, x, y - 1, 1, 1, lcol); px(g, x - 2, y + 1, 1, 1, dcol); px(g, x + 2, y, 1, 1, dcol); }
      else { px(g, x, y, 2, 1, lcol); px(g, x - 1, y + 1, 1, 1, dcol); px(g, x + 2, y + 1, 1, 1, dcol); }
    }
    for (let k = 0; k < 1100; k++) {
      const tx = 3 + Math.floor(rng() * (N - 6)), ty = 3 + Math.floor(rng() * (N - 6));
      const i = idxOf(tx, ty);
      if (water[i] || dirt[i] !== 1 && dirt[i] !== 3) continue;
      const x = tx * 16 + Math.floor(rng() * 16), y = ty * 16 + Math.floor(rng() * 16);
      px(g, x, y, 2, 1, rng() < 0.5 ? '#77603f' : '#6d583a'); px(g, x, y - 1, 1, 1, '#b39567');
    }
    world.ground = c;
  }

  // ---------- 4C) Dekorlar, kaynak düğümleri, mini harita ----------
  const FLOWER_TYPES = ['white', 'yellow', 'purple', 'pink', 'blue', 'red'];
  const NODE_CELL = 64;
  const SPACE_CELL = 40;

  function adjacentWater(world, tx, ty) {
    for (let dy = -1; dy <= 1; dy++) for (let dx = -1; dx <= 1; dx++) {
      if (!dx && !dy) continue;
      const nx = tx + dx, ny = ty + dy;
      if (nx < 0 || ny < 0 || nx >= N || ny >= N) return true;
      if (world.water[idxOf(nx, ny)]) return true;
    }
    return false;
  }
  function indexNode(world, node) {
    const k = Math.floor(node.x / NODE_CELL) + ',' + Math.floor(node.y / NODE_CELL);
    let arr = world.nodeCells.get(k);
    if (!arr) { arr = []; world.nodeCells.set(k, arr); }
    arr.push(node);
  }
  /** Oyuncunun çevresindeki kaynak düğümlerini uzamsal ızgaradan toplar. */
  function nodesNear(world, x, y, r = 80) {
    const res = [];
    const cx0 = Math.floor((x - r) / NODE_CELL), cx1 = Math.floor((x + r) / NODE_CELL);
    const cy0 = Math.floor((y - r) / NODE_CELL), cy1 = Math.floor((y + r) / NODE_CELL);
    for (let cy = cy0; cy <= cy1; cy++) for (let cx = cx0; cx <= cx1; cx++) {
      const arr = world.nodeCells.get(cx + ',' + cy);
      if (arr) for (let i = 0; i < arr.length; i++) res.push(arr[i]);
    }
    return res;
  }
  function decorSprite(type, variant = 0) {
    const arr = Sprites.world[type];
    if (!arr || !arr.length) return null;
    return arr[Math.abs(variant | 0) % arr.length];
  }
  function nodeSprite(node) {
    const W = Sprites.world, info = NODE_INFO[node.type];
    if (node.depleted) {
      if (node.type === 'bush') return W.bush_bare[node.variant % 2];
      if (info.depleted === 'stump') return W.stump[node.variant % 2];
      if (info.depleted === 'pebbles') return W.pebbles[0];
      return null;
    }
    const arr = W[node.type];
    return arr ? arr[node.variant % arr.length] : null;
  }
  /** Dekoratif nesne ekler; collide=true ise çarpışma kutusunu da kaydeder. */
  function addDecor(world, type, x, y, opts = {}) {
    const d = { id: world.nextObjId++, type, x, y, variant: opts.variant || 0 };
    world.decor.push(d);
    const spec = DECOR_COLLIDERS[type];
    if (opts.collide && spec) {
      let e;
      if (spec.type === 'circle') e = { kind: 'circle', x: x + spec.ox, y: y + spec.oy, r: spec.r, decor: d };
      else e = { kind: 'rect', x0: x + spec.ox, y0: y + spec.oy, x1: x + spec.ox + spec.w, y1: y + spec.oy + spec.h, decor: d };
      addCollider(world, e); d.collider = e;
      const rr = spec.type === 'circle' ? spec.r + 16 : Math.max(22, Math.hypot(spec.w, spec.h) * 0.5 + 12);
      reserveCircle(world, x + (spec.ox || 0), y - 6 + (spec.oy || 0), rr);
    }
    return d;
  }

  function ensureExtraSprites() {
    if (Sprites.world.dock) return;
    Sprites.world.dock = [createCanvas(52, 26, (g) => {
      ellipseShadow(g, 26, 21, 22, 3.5, 0.2);
      for (const wx of [6, 24, 42]) { px(g, wx, 11, 4, 13, '#2a1b11'); px(g, wx, 12, 3, 11, '#8a5c35'); px(g, wx, 12, 1, 10, '#b17d4b'); }
      px(g, 2, 6, 48, 13, '#1b130d');
      for (let i = 0; i < 8; i++) { const x0 = 4 + Math.round(i * 5.8); px(g, x0, 8, 5, 10, i % 2 ? '#9a693c' : '#86582f'); px(g, x0, 8, 4, 1, '#b98550'); px(g, x0, 16, 5, 2, '#5e3c22'); }
      px(g, 3, 7, 46, 2, '#c08d57'); px(g, 3, 17, 46, 2, '#55351d');
      px(g, 4, 10, 44, 1, '#c9b384');
    })];
  }

  function computeForest(world) {
    for (let ty = 0; ty < N; ty++) for (let tx = 0; tx < N; tx++) {
      let f = nfbm(tx * 0.078 + 3.3, ty * 0.078 + 8.1, world.seed + 301, 3);
      const cd = Math.hypot((tx + 0.5 - CLEAR_X) / 12.5, (ty + 0.5 - CLEAR_Y) / 9.0);
      f *= smoothstep(0.85, 2.0, cd);
      world.forestMap[idxOf(tx, ty)] = f;
    }
  }

  function generateDecor(world, rng) {
    ensureExtraSprites();
    const water = world.water, dirt = world.dirt, reserved = world.reserved;

    // --- Bekçi Açıklığı: kulübe ve çevresindeki eşyalar ---
    addDecor(world, 'cabin', CABIN_POS.x, CABIN_POS.y, { collide: true });
    addDecor(world, 'chest', 1336, 1138, { collide: true });
    addDecor(world, 'barrel', 1354, 1112, { collide: true });
    addDecor(world, 'barrel', 1250, 1124, { collide: true, variant: 1 });
    addDecor(world, 'crate', 1206, 1120, { collide: true });
    addDecor(world, 'crate', 1346, 1168, { collide: true, variant: 1 });
    addDecor(world, 'bench', 1164, 1128, { collide: true });
    addDecor(world, 'garden', 1398, 1116, { collide: true });
    addDecor(world, 'sign', 1150, 1172, {});
    addDecor(world, 'fence_h', 1328, 1216, { collide: true });
    addDecor(world, 'fence_h', 1364, 1216, { collide: true });
    addDecor(world, 'fence_h', 1400, 1216, { collide: true });
    addDecor(world, 'fence_v', 1420, 1216, { collide: true });
    addDecor(world, 'fence_v', 1420, 1200, { collide: true });
    // Kulübe önü ve bahçe çevresine elle yerleştirilmiş çiçekler
    const nearFlowers = [
      [1266, 1122, 'pink'], [1282, 1126, 'yellow'], [1304, 1124, 'white'], [1318, 1127, 'red'], [1332, 1122, 'purple'],
      [1240, 1104, 'white'], [1366, 1096, 'yellow'], [1376, 1134, 'blue'], [1430, 1132, 'pink'], [1234, 1146, 'purple'],
      [1142, 1150, 'yellow'], [1414, 1240, 'white'], [1300, 1236, 'blue'], [1204, 1232, 'pink']
    ];
    for (const [fx, fy, ftype] of nearFlowers) addDecor(world, 'flower_' + ftype, fx, fy, { variant: Math.floor(rng() * 2) });
    reserveCircle(world, 1398, 1112, 46);

    // --- Simgesel noktalar ---
    const lm = world.landmarkSeeds;
    for (const L of lm) {
      if (L.kind === 'ancient') {
        addDecor(world, 'ancient_tree', L.x, L.y + 6, { collide: true });
        for (let k = 0; k < 14; k++) {
          const a = rng() * Math.PI * 2, r = 30 + rng() * 44;
          const fx = L.x + Math.cos(a) * r, fy = L.y + Math.sin(a) * r * 0.75 + 6;
          if (waterAtPx(world, fx, fy)) continue;
          const types = ['flower_purple', 'flower_blue', 'mushroom', 'fern', 'flower_white'];
          addDecor(world, types[Math.floor(rng() * types.length)], fx, fy, { variant: Math.floor(rng() * 3) });
        }
      } else if (L.kind === 'stones') {
        for (let i = 0; i < 6; i++) {
          const a = (i / 6) * Math.PI * 2 + 0.32;
          const sx = L.x + Math.cos(a) * 46, sy = L.y + Math.sin(a) * 46 * 0.74 + 4;
          if (waterAtPx(world, sx, sy - 6)) continue;
          addDecor(world, 'stone_stand', sx, sy, { collide: true, variant: i });
        }
        addDecor(world, 'flower_blue', L.x - 6, L.y + 4, { variant: 0 });
        addDecor(world, 'flower_white', L.x + 5, L.y + 9, { variant: 1 });
      }
    }

    // --- Göl kıyısı: iskele, nilüferler ve sazlıklar ---
    const lakeRow = 77;
    let dockPlaced = false;
    for (let tx = 63; tx < N - 8 && !dockPlaced; tx++) {
      const i = idxOf(tx, lakeRow), prev = idxOf(tx - 1, lakeRow);
      if (!water[i] && water[prev] && !reserved[i]) {
        // İskele kıyıdan suya doğru uzanır
        addDecor(world, 'dock', tx * TILE + 10, lakeRow * TILE + 16, {});
        dockPlaced = true;
      }
    }
    for (const body of WATER_BODIES) {
      const pads = Math.max(8, Math.round(body.rx * body.ry * 0.62));
      for (let k = 0; k < pads * 3; k++) {
        if (k > pads * 8) break;
        const a = rng() * Math.PI * 2, rr = Math.sqrt(rng()) * 0.9;
        const x = (body.x + Math.cos(a) * rr * body.rx) * TILE, y = (body.y + Math.sin(a) * rr * body.ry) * TILE;
        if (!waterAtPx(world, x, y)) continue;
        if (rng() > 0.45) continue;
        if (Math.hypot(x - (body.x - 0.5) * TILE, y - (body.y - 0.2) * TILE) < 5) continue;
        addDecor(world, 'lilypad', x, y, { variant: rng() < 0.2 ? 1 : 0 });
      }
      // Sazlıklar: göletlerin kıyısındaki kara karolarına
      const reeds = body.name === 'Sazlık Göleti' ? 54 : 16;
      let placed = 0, tries = 0;
      while (placed < reeds && tries++ < 1400) {
        const a = rng() * Math.PI * 2, rr = 0.93 + rng() * 0.16;
        const tx = Math.floor(body.x + Math.cos(a) * rr * body.rx), ty = Math.floor(body.y + Math.sin(a) * rr * body.ry);
        if (!inTiles(tx, ty) || water[idxOf(tx, ty)] || reserved[idxOf(tx, ty)]) continue;
        if (rng() > 0.5) continue;
        const x = tx * TILE + 4 + rng() * 8, y = ty * TILE + 7 + rng() * 6;
        if (waterAtPx(world, x, y)) continue;
        addDecor(world, 'cattail', x, y, { variant: 0 }); placed++;
      }
    }

    // --- Rastgele orman dekoru: çiçekler, eğrelti otları, mantarlar, çakıllar ---
    const forestMap = world.forestMap;
    let fCount = 0;
    for (let k = 0; k < 12000 && fCount < 430; k++) {
      const tx = 4 + Math.floor(rng() * (N - 8)), ty = 4 + Math.floor(rng() * (N - 8));
      const i = idxOf(tx, ty);
      if (water[i] || dirt[i] || reserved[i] || adjacentWater(world, tx, ty)) continue;
      const f = forestMap[i];
      if (f > 0.62) continue;
      if (rng() > 0.24 + (1 - f) * 0.25) continue;
      const hue = nfbm(tx * 0.06 + 31, ty * 0.06 + 17, world.seed + 401, 2);
      const ftype = FLOWER_TYPES[Math.min(5, Math.floor(hue * 6))];
      const cluster = 1 + Math.floor(rng() * 3);
      for (let c = 0; c < cluster && fCount < 430; c++) {
        const x = tx * TILE + 4 + rng() * 9 + (rng() - 0.5) * 12, y = ty * TILE + 8 + rng() * 6 + (rng() - 0.5) * 7;
        if (waterAtPx(world, x, y)) continue;
        addDecor(world, 'flower_' + ftype, x, y, { variant: Math.floor(rng() * 2) });
        fCount++;
      }
    }
    let fernCount = 0;
    for (let k = 0; k < 9000 && fernCount < 260; k++) {
      const tx = 4 + Math.floor(rng() * (N - 8)), ty = 4 + Math.floor(rng() * (N - 8));
      const i = idxOf(tx, ty);
      if (water[i] || dirt[i] || reserved[i] || adjacentWater(world, tx, ty)) continue;
      if (forestMap[i] < 0.4 || rng() > 0.3) continue;
      addDecor(world, 'fern', tx * TILE + 3 + rng() * 10, ty * TILE + 8 + rng() * 6, { variant: Math.floor(rng() * 3) });
      fernCount++;
    }
    let shroomCount = 0;
    for (let k = 0; k < 7000 && shroomCount < 110; k++) {
      const tx = 4 + Math.floor(rng() * (N - 8)), ty = 4 + Math.floor(rng() * (N - 8));
      const i = idxOf(tx, ty);
      if (water[i] || dirt[i] || reserved[i] || adjacentWater(world, tx, ty)) continue;
      if (forestMap[i] < 0.54 || rng() > 0.22) continue;
      addDecor(world, 'mushroom', tx * TILE + 3 + rng() * 10, ty * TILE + 8 + rng() * 5, { variant: rng() < 0.65 ? 0 : 1 });
      shroomCount++;
    }
    let pebCount = 0;
    for (let k = 0; k < 5000 && pebCount < 150; k++) {
      const tx = 4 + Math.floor(rng() * (N - 8)), ty = 4 + Math.floor(rng() * (N - 8));
      const i = idxOf(tx, ty);
      if (water[i] || reserved[i] || adjacentWater(world, tx, ty)) continue;
      if (dirt[i] !== 2 && dirt[i] !== 4 && rng() > 0.07) continue;
      addDecor(world, 'pebble_decor', tx * TILE + 3 + rng() * 10, ty * TILE + 8 + rng() * 5, { variant: 0 });
      pebCount++;
    }
  }

  // ---------- Kaynak düğümlerinin yerleştirilmesi ----------
  const SPACE_MAP = new Map(); // yerleştirme sırasında geçici uzamsal indeks
  function spaceKey(x, y) { return Math.floor(x / SPACE_CELL) + ',' + Math.floor(y / SPACE_CELL); }
  function spaceAdd(o) {
    const k = spaceKey(o.x, o.y);
    let a = SPACE_MAP.get(k);
    if (!a) { a = []; SPACE_MAP.set(k, a); }
    a.push(o);
  }
  function spaceBlocked(x, y, r, filter) {
    const cx0 = Math.floor((x - r) / SPACE_CELL), cx1 = Math.floor((x + r) / SPACE_CELL);
    const cy0 = Math.floor((y - r) / SPACE_CELL), cy1 = Math.floor((y + r) / SPACE_CELL);
    for (let cy = cy0; cy <= cy1; cy++) for (let cx = cx0; cx <= cx1; cx++) {
      const a = SPACE_MAP.get(cx + ',' + cy);
      if (!a) continue;
      for (let k = 0; k < a.length; k++) {
        const o = a[k];
        if (filter && !filter(o)) continue;
        const dx = o.x - x, dy = o.y - y;
        if (dx * dx + dy * dy < r * r) return true;
      }
    }
    return false;
  }
  const TREE_KINDS = { oak: 1, pine: 1, birch: 1 };

  function generateNodes(world, rng) {
    SPACE_MAP.clear();
    const { water, reserved, forestMap } = world;
    const add = (type, x, y, variant) => {
      const info = NODE_INFO[type];
      const node = {
        id: world.nextObjId++, type, x, y, hp: info.maxHp, maxHp: info.maxHp,
        variant: variant === undefined ? Math.floor(rng() * 4) : variant,
        depleted: false, respawnAt: 0, gaveBonus: false, hitT: 0
      };
      world.nodes.push(node); indexNode(world, node);
      if (info.solidR > 0) { node.collider = { kind: 'circle', x, y: y - 2, r: info.solidR, node }; addCollider(world, node.collider); }
      spaceAdd({ x, y, kind: type });
      return node;
    };
    const canAt = (tx, ty) => {
      if (tx < 4 || ty < 4 || tx > N - 5 || ty > N - 5) return false;
      const i = idxOf(tx, ty);
      if (water[i] || reserved[i] || adjacentWater(world, tx, ty)) return false;
      return true;
    };
    const randPos = (tx, ty) => [tx * TILE + 8 + (rng() - 0.5) * 6, ty * TILE + 11 + (rng() - 0.5) * 5];

    // 1) Açıklığın çevresinde oyuncunun ilk dakikalarda bulabileceği kaynak halkası
    const ringTypes = ['rock', 'bush', 'fiber', 'branch', 'fiber', 'bush', 'rock', 'fiber', 'branch', 'bush', 'rock', 'fiber', 'bush', 'branch'];
    let rIdx = 0;
    for (let k = 0; k < 40; k++) {
      const a = (k / 40) * Math.PI * 2 + 0.4;
      let placed = false;
      for (let attempt = 0; attempt < 5 && !placed; attempt++) {
        const R = 13.2 + attempt * 1.2 + rng() * 1.2;
        const tx = Math.round(CLEAR_X + Math.cos(a) * R * 1.18), ty = Math.round(CLEAR_Y + Math.sin(a) * R * 0.88);
        if (!canAt(tx, ty)) continue;
        const [x, y] = randPos(tx, ty);
        if (spaceBlocked(x, y, 20, null)) continue;
        add(ringTypes[rIdx++ % ringTypes.length], x, y, Math.floor(rng() * 3));
        placed = true;
      }
    }

    // 2) Ağaçlar (orman gürültüsüne göre sıklaşır)
    let trees = 0;
    for (let k = 0; k < 34000 && trees < 1750; k++) {
      const tx = 4 + Math.floor(rng() * (N - 8)), ty = 4 + Math.floor(rng() * (N - 8));
      if (!canAt(tx, ty)) continue;
      const f = forestMap[idxOf(tx, ty)];
      if (f < 0.43) continue;
      const dens = smoothstep(0.43, 0.74, f);
      if (rng() > dens * 1.02) continue;
      const [x, y] = randPos(tx, ty);
      if (spaceBlocked(x, y, 23.5, (o) => TREE_KINDS[o.kind])) continue;
      if (spaceBlocked(x, y, 13, null)) continue;
      const bn = nfbm(tx * 0.055 + 11, ty * 0.055 + 7, world.seed + 333, 2);
      const type = bn > 0.585 ? 'pine' : bn < 0.41 ? 'birch' : 'oak';
      add(type, x, y);
      trees++;
    }
    // 3) Çalılar
    let bushes = 0;
    for (let k = 0; k < 9000 && bushes < 330; k++) {
      const tx = 4 + Math.floor(rng() * (N - 8)), ty = 4 + Math.floor(rng() * (N - 8));
      if (!canAt(tx, ty)) continue;
      if (forestMap[idxOf(tx, ty)] > 0.74 || rng() > 0.55) continue;
      const [x, y] = randPos(tx, ty);
      if (spaceBlocked(x, y, 19, null)) continue;
      add('bush', x, y, Math.floor(rng() * 2)); bushes++;
    }
    // 4) Kayalar
    let rocks = 0;
    for (let k = 0; k < 9000 && rocks < 195; k++) {
      const tx = 4 + Math.floor(rng() * (N - 8)), ty = 4 + Math.floor(rng() * (N - 8));
      if (!canAt(tx, ty)) continue;
      if (rng() > 0.5) continue;
      const [x, y] = randPos(tx, ty);
      if (spaceBlocked(x, y, 23, null)) continue;
      add('rock', x, y); rocks++;
    }
    // 5) Lif otları
    let fibers = 0;
    for (let k = 0; k < 11000 && fibers < 250; k++) {
      const tx = 4 + Math.floor(rng() * (N - 8)), ty = 4 + Math.floor(rng() * (N - 8));
      if (!canAt(tx, ty)) continue;
      if (forestMap[idxOf(tx, ty)] > 0.66 || rng() > 0.55) continue;
      const [x, y] = randPos(tx, ty);
      if (spaceBlocked(x, y, 14, null)) continue;
      add('fiber', x, y); fibers++;
    }
    // 6) Kuru dallar
    let branches = 0;
    for (let k = 0; k < 9000 && branches < 185; k++) {
      const tx = 4 + Math.floor(rng() * (N - 8)), ty = 4 + Math.floor(rng() * (N - 8));
      if (!canAt(tx, ty)) continue;
      if (forestMap[idxOf(tx, ty)] < 0.42 || rng() > 0.5) continue;
      const [x, y] = randPos(tx, ty);
      if (spaceBlocked(x, y, 15, null)) continue;
      add('branch', x, y, 0); branches++;
    }
    // 7) Devrik kütükler
    let logs = 0;
    for (let k = 0; k < 4000 && logs < 36; k++) {
      const tx = 4 + Math.floor(rng() * (N - 8)), ty = 4 + Math.floor(rng() * (N - 8));
      if (!canAt(tx, ty)) continue;
      if (forestMap[idxOf(tx, ty)] < 0.52 || rng() > 0.6) continue;
      const [x, y] = [tx * TILE + 8, ty * TILE + 11];
      if (spaceBlocked(x, y, 34, null)) continue;
      add('log', x, y, 0); logs++;
    }
    // 8) Altın damarları: açıklıktan uzak, ormanın derinliklerinde (eski kayıtların düğüm kimlikleri kaymasın diye en sona eklendi)
    let goldNodes = 0;
    for (let k = 0; k < 16000 && goldNodes < 28; k++) {
      const tx = 4 + Math.floor(rng() * (N - 8)), ty = 4 + Math.floor(rng() * (N - 8));
      if (!canAt(tx, ty)) continue;
      const cd = Math.hypot((tx + 0.5 - CLEAR_X) / 1.15, ty + 0.5 - CLEAR_Y);
      if (cd < 24) continue;
      if (rng() > 0.6) continue;
      const [x, y] = randPos(tx, ty);
      if (spaceBlocked(x, y, 24, null)) continue;
      add('gold_rock', x, y, goldNodes % 2); goldNodes++;
    }
    // 9) Elmas damarları: daha da uzak ve nadir; Altın Kazma olmadan kırılamaz
    let diamondNodes = 0;
    for (let k = 0; k < 18000 && diamondNodes < 18; k++) {
      const tx = 4 + Math.floor(rng() * (N - 8)), ty = 4 + Math.floor(rng() * (N - 8));
      if (!canAt(tx, ty)) continue;
      const cd = Math.hypot((tx + 0.5 - CLEAR_X) / 1.15, ty + 0.5 - CLEAR_Y);
      if (cd < 30) continue;
      if (rng() > 0.55) continue;
      const [x, y] = randPos(tx, ty);
      if (spaceBlocked(x, y, 24, null)) continue;
      add('diamond_rock', x, y, diamondNodes % 2); diamondNodes++;
    }
  }
  // ---------- Mini harita ön çizimi (2px / karo) ----------
  function renderMinimapBase(world) {
    const S = 2;
    const c = createCanvas(N * S, N * S);
    const g = c.getContext('2d');
    for (let ty = 0; ty < N; ty++) {
      for (let tx = 0; tx < N; tx++) {
        const i = idxOf(tx, ty);
        let col;
        if (world.water[i]) col = world.depth[i] >= 3 ? '#235a75' : '#2f7591';
        else if (world.dirt[i] === 1) col = '#9a7c52';
        else if (world.dirt[i] === 3) col = '#b09163';
        else if (world.dirt[i] === 2 || world.dirt[i] === 4) col = adjacentWater(world, tx, ty) ? '#c3ad76' : '#5e7f45';
        else if (adjacentWater(world, tx, ty)) col = '#c3ad76';
        else {
          const f = clamp(world.forestMap[i], 0, 1);
          const r = Math.round(lerp(74, 30, f)), gg = Math.round(lerp(128, 68, f)), b = Math.round(lerp(66, 42, f));
          col = `rgb(${r},${gg},${b})`;
        }
        g.fillStyle = col; g.fillRect(tx * S, ty * S, S, S);
      }
    }
    // Ağaç kümeleri haritada koyu leke olarak görünür
    for (const n of world.nodes) {
      if (n.depleted) continue;
      const tx = Math.floor(n.x / TILE), ty = Math.floor(n.y / TILE);
      if (TREE_KINDS[n.type]) {
        g.fillStyle = 'rgba(18, 48, 30, 0.72)';
        g.fillRect(tx * S - 1, ty * S - 2, 4, 4);
        g.fillStyle = 'rgba(120, 178, 104, 0.42)';
        g.fillRect(tx * S - 1, ty * S - 2, 2, 2);
      } else if (n.type === 'rock') { g.fillStyle = '#8a969c'; g.fillRect(tx * S, ty * S, 2, 2); }
      else if (n.type === 'gold_rock') {
        // Altın damarı: parlak sarı nokta
        g.fillStyle = '#7a5a10'; g.fillRect(tx * S - 1, ty * S - 1, 4, 4);
        g.fillStyle = '#f5c542'; g.fillRect(tx * S - 1, ty * S - 1, 3, 3);
        g.fillStyle = '#fff3b0'; g.fillRect(tx * S - 1, ty * S - 1, 1, 1);
      } else if (n.type === 'diamond_rock') {
        // Elmas damarı: parlak camgöbeği nokta
        g.fillStyle = '#123a4a'; g.fillRect(tx * S - 1, ty * S - 1, 4, 4);
        g.fillStyle = '#6fdcf5'; g.fillRect(tx * S - 1, ty * S - 1, 3, 3);
        g.fillStyle = '#e6fdff'; g.fillRect(tx * S, ty * S - 1, 1, 1);
      }
      else if (n.type === 'bush') { g.fillStyle = '#2c6138'; g.fillRect(tx * S, ty * S, 2, 2); }
    }
    // Simgesel noktalar
    for (const L of world.landmarkSeeds) {
      const mx = Math.round(L.x / TILE * S), my = Math.round(L.y / TILE * S);
      if (L.kind === 'ancient') {
        g.fillStyle = '#0d2418'; g.beginPath(); g.arc(mx, my, 6.5, 0, Math.PI * 2); g.fill();
        g.fillStyle = '#7fd06a'; g.beginPath(); g.arc(mx, my, 4.4, 0, Math.PI * 2); g.fill();
        g.fillStyle = '#efffd6'; g.fillRect(mx - 1, my - 1, 2, 2);
      } else {
        g.fillStyle = '#1a2024'; g.beginPath(); g.arc(mx, my, 6.5, 0, Math.PI * 2); g.fill();
        g.fillStyle = '#aab4b8';
        g.fillRect(mx - 4, my - 4, 2, 2); g.fillRect(mx + 2, my - 4, 2, 2); g.fillRect(mx - 4, my + 2, 2, 2); g.fillRect(mx + 2, my + 2, 2, 2);
        g.fillRect(mx - 3, my - 1, 6, 2);
      }
    }
    // Kulübe işareti
    const cx = Math.round(CABIN_POS.x / TILE * S), cy = Math.round(CABIN_POS.y / TILE * S);
    g.fillStyle = '#2a1b11'; g.fillRect(cx - 5, cy - 4, 10, 8);
    g.fillStyle = '#d98a4a'; g.fillRect(cx - 4, cy - 3, 8, 3);
    g.fillStyle = '#ffd98a'; g.fillRect(cx - 2, cy, 4, 3);
    world.minimapCanvas = c;
  }

  /** Ağaçlık alan dışındaki bölge adını döndürür. */
  function regionNameAt(x, y) {
    for (const r of REGION_DEFS) {
      if (Math.hypot(x - r.x, y - r.y) <= r.r) return r.name;
    }
    // Göllerin üzerindeysen göl adını göster
    const tx = x / TILE, ty = y / TILE;
    for (const b of WATER_BODIES) {
      const dx = (tx - b.x) / (b.rx + 1.4), dy = (ty - b.y) / (b.ry + 1.4);
      if (dx * dx + dy * dy < 1) return b.name;
    }
    return 'Kuytu Orman';
  }

  /** Tohumdan tüm dünyayı üretir (menü önizlemesi ve oyun aynı işlevi kullanır). */
  function generateWorld(seed) {
    seed = seed >>> 0;
    const world = {
      seed,
      water: new Uint8Array(N * N), depth: new Uint8Array(N * N),
      path: new Uint8Array(N * N), dirt: new Uint8Array(N * N),
      reserved: new Uint8Array(N * N), forestMap: new Float32Array(N * N),
      buckets: new Map(), nodeCells: new Map(), nodes: [], decor: [],
      nextObjId: 1, landmarkSeeds: null, landmarks: null, ground: null, minimapCanvas: null
    };
    generateWater(world, seed);
    // Simgesel noktaların kara üzerindeki kesin konumları
    const anc = findLandNear(world, 96.5, 90.5);
    const stc = findLandNear(world, 45.0, 37.0);
    world.landmarkSeeds = [
      { kind: 'ancient', tx: anc[0], ty: anc[1], x: (anc[0] + 0.5) * TILE, y: (anc[1] + 0.5) * TILE, clear: 74 },
      { kind: 'stones', tx: stc[0], ty: stc[1], x: (stc[0] + 0.5) * TILE, y: (stc[1] + 0.5) * TILE, clear: 108 }
    ];
    world.landmarks = { ancient: world.landmarkSeeds[0], stones: world.landmarkSeeds[1] };
    computeForest(world);
    generatePathsAndDirt(world);
    renderGround(world);
    const rng = mulberry32((seed ^ 0x9e3779b9) >>> 0);
    generateDecor(world, rng);
    generateNodes(world, rng);
    renderMinimapBase(world);
    return world;
  }

  // ======================================================================
  // 5) OYUN DURUMU, KAYIT / YÜKLEME VE AYARLAR
  // ======================================================================
  const G = {
    mode: 'menu',              // 'menu' | 'playing' | 'dead'
    modal: null,               // 'inventory' | 'craft' | 'pause' | 'gameover'
    submodal: null,            // 'settings' | 'confirm'
    transitioning: false,
    world: null, seed: 0,
    day: 1, time: 8 * 60, t: 0,
    // Oyuncu
    px: SPAWN_POS.x, py: SPAWN_POS.y, dir: 'down', moving: false, running: false, resting: false,
    animT: 0, frame: 0, hp: 100, hunger: 100, energy: 100,
    inv: new Array(MAX_INV).fill(null), hotIndex: 0, invSel: 0,
    torchOn: false, lightId: null, exhausted: false,
    attackT: 0, attackCd: 0, sleepCd: 0, fishing: null,
    godMode: false, adminSpeed: 1, adminTimeScale: 1,
    weather: { type: 'clear', t: 90, fade: 0 }, rainSoundT: 0,
    invuln: 0, hurtT: 0, harvestCd: 0, swingT: 0, swingTool: null, swingTier: 0,
    interactHeld: false, restHeld: false, touchRest: false, touchRun: false,
    quests: { done: {}, prog: {}, regions: [] },
    stats: { wood: 0, stone: 0, crafted: 0, survived: 0 },
    structures: [], creatures: [], particles: [], floaters: [], groundItems: [],
    renderCamX: 0, renderCamY: 0, spawnToastShown: false,
    cam: { x: 0, y: 0, init: false }, shake: 0,
    autosaveT: AUTOSAVE_INTERVAL, creatureSpawnT: 5, ambientT: 0,
    phase: 'day', prevPhase: 'day', darkness: 0,
    deathCause: '', gameoverShown: false, gameoverTimer: 0,
    confirmCb: null, settingsParent: null, pauseSaveState: '', lookOpen: false,
    previewWorld: null, previewT: 0, previewFire: null,
    starveWarnT: 0, hungryWarnT: 0, lastRegion: '', region: 'Bekçi Açıklığı',
    dangerText: '', trackT: 0, lowHpWarned: false,
    interactTarget: null, promptVisible: false, promptText: '', hintNightWait: false
  };
  const View = { zoom: 3, w: 640, h: 360, lightCanvas: null, lightCtx: null };
  let Settings = { ...DEFAULT_SETTINGS };
  let saveInfoCache = null;

  // ---------- Zaman / gün ışığı yardımcıları ----------
  /** 0 (tam gündüz) ile 1 (derin gece) arasında karanlık katsayısı. */
  function darknessAt(min) {
    if (min < 270 || min >= 1230) return 1;
    if (min < 390) return 1 - smoothstep(270, 390, min);   // şafak: 04:30 - 06:30
    if (min < 1080) return 0;                              // gündüz: 06:30 - 18:00
    return smoothstep(1080, 1230, min);                    // alacakaranlık: 18:00 - 20:30
  }
  /** Günün evresi: gündüz, alacakaranlık (18:00-19:30), gece (19:30-04:30), şafak (04:30-06:30). */
  function phaseAt(min) {
    const d = darknessAt(min);
    if (d >= 0.55) return 'night';
    if (min >= 270 && min < 390) return 'dawn';
    if (min >= 1080 && min < 1230) return 'dusk';
    return 'day';
  }
  const PHASE_INFO = {
    day: { label: 'Gündüz', icon: 'sun', cls: '' },
    dusk: { label: 'Alacakaranlık', icon: 'sun', cls: 'dusk' },
    night: { label: 'Gece', icon: 'moon', cls: 'night' },
    dawn: { label: 'Şafak', icon: 'sun', cls: 'dusk' }
  };
  /** Oyun saatini gerçek 24 saat / 60 dakika biçiminde yazar (asla 19:98 gibi bir değer üretmez). */
  function timeString(min) {
    const total = Math.floor(((Number(min) || 0) % 1440 + 1440) % 1440);
    const hh = Math.floor(total / 60) % 24, mm = total % 60;
    return pad2(hh) + ':' + pad2(mm);
  }
  function formatDuration(sec) {
    sec = Math.max(0, Math.floor(sec));
    const m = Math.floor(sec / 60), s = sec % 60;
    return m > 0 ? `${m} dk ${pad2(s)} sn` : `${s} sn`;
  }

  // ---------- Ayarlar ----------
  function loadSettings() {
    try {
      const raw = localStorage.getItem(SETTINGS_KEY);
      if (!raw) return;
      const s = JSON.parse(raw);
      if (!s || typeof s !== 'object') return;
      if (Number.isFinite(Number(s.music))) Settings.music = clamp(Math.round(Number(s.music)), 0, 100);
      if (Number.isFinite(Number(s.sfx))) Settings.sfx = clamp(Math.round(Number(s.sfx)), 0, 100);
      Settings.shake = s.shake !== false;
      Settings.minimap = s.minimap !== false;
      Settings.muted = s.muted === true;
      Settings.appearance = normalizeLook(s.appearance);
    } catch (e) { /* bozuk ayar kaydı yok sayılır */ }
  }
  function saveSettings() {
    try { localStorage.setItem(SETTINGS_KEY, JSON.stringify(Settings)); } catch (e) { /* depolama kapalı olabilir */ }
  }

  // ---------- Kayıt / yükleme ----------
  function readSaveInfo() {
    try {
      const raw = localStorage.getItem(SAVE_KEY);
      if (!raw) return null;
      const data = JSON.parse(raw);
      if (!data || data.v !== SAVE_VERSION || typeof data.seed !== 'number' || !data.player || !Array.isArray(data.inv)) return null;
      if (!Number.isFinite(Number(data.player.x)) || !Number.isFinite(Number(data.player.y))) return null;
      return data;
    } catch (e) { return null; }
  }
  function clearSave() {
    try { localStorage.removeItem(SAVE_KEY); } catch (e) { /* yok say */ }
    saveInfoCache = null;
  }
  function serializeGame() {
    const nodes = {};
    for (const n of G.world.nodes) {
      if (n.depleted || n.hp < n.maxHp || n.gaveBonus) {
        nodes[n.id] = [n.hp, n.depleted ? Math.max(1, Math.ceil(n.respawnAt - G.t)) : 0, n.gaveBonus ? 1 : 0];
      }
    }
    return {
      v: SAVE_VERSION, seed: G.world.seed, savedAt: Date.now(),
      day: G.day, time: round1(G.time), playT: round1(G.stats.survived),
      player: {
        x: Math.round(G.px * 10) / 10, y: Math.round(G.py * 10) / 10, dir: G.dir,
        hp: round1(G.hp), hunger: round1(G.hunger), energy: round1(G.energy),
        torchOn: !!G.torchOn, lightId: G.lightId || null,
        look: { ...Character }
      },
      inv: G.inv.map((s) => (s ? [s.id, s.count] : null)),
      hotIndex: G.hotIndex,
      quests: {
        done: QUESTS.filter((q) => G.quests.done[q.id]).map((q) => q.id),
        prog: { ...G.quests.prog },
        regions: G.quests.regions.slice()
      },
      stats: { wood: G.stats.wood, stone: G.stats.stone, crafted: G.stats.crafted },
      admin: { god: !!G.godMode, speed: G.adminSpeed || 1, timeScale: G.adminTimeScale || 1 },
      weather: { type: G.weather.type, t: round1(G.weather.t), fade: round1(G.weather.fade) },
      nodes,
      structures: G.structures.map((s) => ({
        id: s.id, big: !!s.big, x: Math.round(s.x), y: Math.round(s.y),
        fuel: round1(s.fuel || 0), lit: !!s.lit, starter: !!s.starter, uses: Math.max(0, Math.round(Number(s.uses) || 0))
      }))
    };
  }
  /** Oyunu localStorage'a kaydeder. manual=false ise otomatik kayıt göstergesi çıkar. */
  function saveGame(manual = false) {
    if (G.mode !== 'playing' || !G.world) return false;
    try {
      const data = serializeGame();
      localStorage.setItem(SAVE_KEY, JSON.stringify(data));
      saveInfoCache = data;
      if (!manual) showAutosaveChip('Otomatik kaydedildi');
      return true;
    } catch (e) {
      if (manual) setPauseSaveState('Kayıt yapılamadı — tarayıcı depolaması kapalı olabilir.', 'error');
      return false;
    }
  }

  // ---------- Yapı çarpışma kutuları ----------
  function structureCollider(s) {
    if (s.id === 'campfire') return { kind: 'circle', x: s.x, y: s.y - 3, r: s.big ? 12 : 8, struct: s };
    if (s.id === 'shelter') return { kind: 'rect', x0: s.x - 23, y0: s.y - 22, x1: s.x + 23, y1: s.y - 4, struct: s };
    return null;
  }
  function attachStructureCollider(world, s) {
    if (s.collider) return;
    const c = structureCollider(s);
    if (c) { s.collider = c; addCollider(world, c); }
  }
  function detachStructureCollider(world, s) {
    if (s.collider) { removeCollider(world, s.collider); s.collider = null; }
  }

  /** Yeni oyun için tüm çalışma zamanı durumunu sıfırlar. */
  function resetRuntimeState() {
    G.t = 0; G.day = 1; G.time = 8 * 60;
    G.px = SPAWN_POS.x; G.py = SPAWN_POS.y; G.dir = 'down';
    G.moving = false; G.running = false; G.resting = false; G.animT = 0; G.frame = 0;
    G.hp = 100; G.hunger = 100; G.energy = 100;
    G.inv = new Array(MAX_INV).fill(null);
    G.hotIndex = 0; G.invSel = 0; G.torchOn = false; G.lightId = null; G.exhausted = false;
    G.attackT = 0; G.attackCd = 0; G.sleepCd = 0; G.fishing = null;
    G.godMode = false; G.adminSpeed = 1; G.adminTimeScale = 1;
    G.weather = { type: 'clear', t: 90, fade: 0 }; G.rainSoundT = 0;
    G.invuln = 0; G.hurtT = 0; G.harvestCd = 0; G.swingT = 0; G.swingTool = null; G.swingTier = 0;
    G.interactHeld = false; G.restHeld = false; G.touchRest = false; G.touchRun = false;
    G.quests = { done: {}, prog: {}, regions: [] };
    G.stats = { wood: 0, stone: 0, crafted: 0, survived: 0 };
    G.structures = []; G.creatures = []; G.particles = []; G.floaters = []; G.groundItems = [];
    G.spawnToastShown = false; G.hintNightWait = false;
    G.cam = { x: 0, y: 0, init: false }; G.shake = 0;
    G.autosaveT = AUTOSAVE_INTERVAL; G.creatureSpawnT = 5; G.ambientT = 0;
    G.phase = 'day'; G.prevPhase = 'day'; G.darkness = 0;
    G.deathCause = ''; G.gameoverShown = false; G.gameoverTimer = 0;
    G.interactTarget = null; G.promptVisible = false; G.promptText = '';
    G.starveWarnT = 0; G.hungryWarnT = 0; G.lastRegion = ''; G.region = regionNameAt(SPAWN_POS.x, SPAWN_POS.y);
    G.dangerText = ''; G.trackT = 0; G.lowHpWarned = false; G.pauseSaveState = ''; G.lookOpen = false;
  }

  function starterStructure() {
    return { id: 'campfire', x: STARTER_FIRE_POS.x, y: STARTER_FIRE_POS.y, fuel: STARTER_FUEL, lit: true, starter: true, collider: null };
  }

  /** Kayıttan veya sıfırdan oyun dünyasını kurar. */
  function prepareRun(seed, save) {
    resetRuntimeState();
    // Oyun içi rastgelelik (yeniden doğma süreleri, dal/meyve miktarları) için tohumlu üreteç
    G.rng = mulberry32(((seed >>> 0) ^ 0x51ed270b) >>> 0);
    const world = generateWorld(seed);
    G.world = world; G.seed = world.seed;
    if (!save) {
      G.structures.push(starterStructure());
      addItem('fruit', 1, true);
    } else {
      // --- Kayıttaki oyuncu ve istatistikler ---
      const p = save.player;
      G.day = clamp(Math.floor(Number(save.day) || 1), 1, 99999);
      G.time = clamp(Number(save.time) || 480, 0, 1440);
      G.px = clamp(Number(p.x) || SPAWN_POS.x, 24, WORLD_PX - 24);
      G.py = clamp(Number(p.y) || SPAWN_POS.y, 24, WORLD_PX - 24);
      G.dir = ['down', 'up', 'left', 'right'].includes(p.dir) ? p.dir : 'down';
      G.hp = clamp(Number(p.hp) || 100, 1, 100);
      G.hunger = clamp(Number(p.hunger) || 100, 0, 100);
      G.energy = clamp(Number(p.energy) || 100, 0, 100);
      G.torchOn = !!p.torchOn;
      G.lightId = G.torchOn ? (p.lightId && ITEMS[p.lightId] && ITEMS[p.lightId].light ? p.lightId : 'torch') : null;
      G.torchOn = !!G.lightId;
      if (p.look) applyAppearance(p.look);
      G.stats.survived = Math.max(0, Number(save.playT) || 0);
      // --- Envanter ---
      const inv = new Array(MAX_INV).fill(null);
      for (let i = 0; i < MAX_INV; i++) {
        const e = save.inv[i];
        if (Array.isArray(e) && ITEMS[e[0]]) {
          const count = clamp(Math.floor(Number(e[1]) || 0), 0, ITEMS[e[0]].stack);
          if (count > 0) inv[i] = { id: e[0], count };
        } else if (e && typeof e === 'object' && ITEMS[e.id]) {
          const count = clamp(Math.floor(Number(e.count) || 0), 0, ITEMS[e.id].stack);
          if (count > 0) inv[i] = { id: e.id, count };
        }
      }
      G.inv = inv;
      G.hotIndex = clamp(Math.floor(Number(save.hotIndex) || 0), 0, HOTBAR_SIZE - 1);
      // --- Görevler ve istatistikler ---
      if (save.quests && typeof save.quests === 'object') {
        const done = Array.isArray(save.quests.done) ? save.quests.done : [];
        for (const q of QUESTS) if (done.includes(q.id)) G.quests.done[q.id] = true;
        if (save.quests.prog && typeof save.quests.prog === 'object') {
          for (const k of Object.keys(save.quests.prog)) {
            G.quests.prog[k] = Math.max(0, Math.floor(Number(save.quests.prog[k]) || 0));
          }
        }
        G.quests.regions = Array.isArray(save.quests.regions)
          ? save.quests.regions.filter((x) => typeof x === 'string').slice(0, 40) : [];
      } else if (save.tasks) {
        // Eski sürüm kaydı: ilk üç görev yeni zincire aktarılır
        G.quests.prog.wood = Math.min(10, Math.max(0, Math.floor(Number(save.tasks.wood) || 0)));
        G.quests.prog.stone = Math.min(10, Math.max(0, Math.floor(Number(save.tasks.stone) || 0)));
        if (save.tasks.campfire) G.quests.prog.campfire = 1;
        if (save.tasks.done) { G.quests.done.first_steps = true; G.quests.done.solid_ground = true; G.quests.done.light_night = true; }
      }
      // Yanan ışık eşyası envanterde yoksa söndür
      if (G.torchOn && !hasItem(G.lightId)) { G.torchOn = false; G.lightId = null; }
      if (save.stats) {
        G.stats.wood = Math.max(0, Math.floor(Number(save.stats.wood) || 0));
        G.stats.stone = Math.max(0, Math.floor(Number(save.stats.stone) || 0));
        G.stats.crafted = Math.max(0, Math.floor(Number(save.stats.crafted) || 0));
      }
      // --- Kaynak düğümlerinin durumu ---
      const nodeStates = save.nodes && typeof save.nodes === 'object' ? save.nodes : {};
      for (const n of world.nodes) {
        const st = nodeStates[n.id];
        if (!Array.isArray(st)) continue;
        n.hp = clamp(Math.floor(Number(st[0]) || 0), 0, n.maxHp);
        n.gaveBonus = !!st[2];
        if (n.hp <= 0) {
          const respawnIn = Math.max(0, Number(st[1]) || 0);
          if (respawnIn <= 0) { n.hp = n.maxHp; n.depleted = false; n.respawnAt = 0; n.gaveBonus = false; }
          else { n.depleted = true; n.respawnAt = G.t + respawnIn; }
        }
      }
      // --- Yapılar ---
      if (Array.isArray(save.structures)) {
        for (const s of save.structures) {
          if (!s || (s.id !== 'campfire' && s.id !== 'shelter' && s.id !== 'trap')) continue;
          const sx = Number(s.x), sy = Number(s.y);
          if (!Number.isFinite(sx) || !Number.isFinite(sy) || sx < 16 || sy < 16 || sx > WORLD_PX - 16 || sy > WORLD_PX - 16) continue;
          if (waterAtPx(world, sx, sy - 6)) continue;
          const big = s.id === 'campfire' && !!s.big;
          const st = {
            id: s.id, big, x: sx, y: sy, starter: !!s.starter,
            fuel: s.id === 'campfire' ? clamp(Number(s.fuel) || 0, 0, big ? BONFIRE_MAX_FUEL : CAMPFIRE_MAX_FUEL) : 0,
            lit: s.id === 'campfire' ? !!s.lit && (Number(s.fuel) || 0) > 0 : false,
            uses: s.id === 'trap' ? clamp(Math.floor(Number(s.uses) || 8), 1, 8) : 0,
            cd: 0,
            collider: null
          };
          G.structures.push(st);
          attachStructureCollider(world, st);
        }
      }
      // Kayıtta ateş yoksa (bozuk kayıt) oyuncuyu açıklığa geri getir
      if (!G.structures.some((s) => s.id === 'campfire' && s.starter)) {
        // eski sürüm uyumluluğu: başlangıç ateşi yoksa yeniden ekle
        if (G.structures.length === 0) {
          const st = starterStructure(); G.structures.push(st); attachStructureCollider(world, st);
        }
      }
      // Yönetici paneli durumu (ölümsüzlük / hız çarpanları) kayıttan geri yüklenir
      if (save.admin && typeof save.admin === 'object') {
        G.godMode = !!save.admin.god;
        G.adminSpeed = clamp(Number(save.admin.speed) || 1, 1, 4);
        G.adminTimeScale = clamp(Number(save.admin.timeScale) || 1, 1, 10);
      }
      // Hava durumu (yağmur / sis) kayıttan geri yüklenir
      if (save.weather && ['clear', 'rain', 'fog'].includes(save.weather.type)) {
        G.weather = {
          type: save.weather.type,
          t: clamp(Number(save.weather.t) || 60, 5, 240),
          fade: clamp(Number(save.weather.fade) || 0, 0, 1)
        };
      }
      // Oyuncu su içinde veya kaya içindeyse güvenli noktaya taşı
      if (waterAtPx(world, G.px, G.py) || circleHitsColliders(world, G.px, G.py - 2, 5)) {
        G.px = SPAWN_POS.x; G.py = SPAWN_POS.y;
      }
    }
    G.phase = phaseAt(G.time); G.prevPhase = G.phase; G.darkness = darknessAt(G.time);
    return world;
  }
  function startRunFromSave(save) {
    prepareRun(save.seed >>> 0, save);
    enterPlaying(false);
  }
  /** Yeni oyun: tohum verilirse o dünya, verilmezse rastgele bir orman üretilir. */
  function startNewRun(seed) {
    const sd = seed ? (seed >>> 0) : ((Math.floor(Math.random() * 0x7ffffffe) + 1) >>> 0);
    prepareRun(sd, null);
    enterPlaying(true);
  }

  // ======================================================================
  // 6) ARAYÜZ — HUD, bildirimler, mini harita, envanter, üretim, menüler
  // ======================================================================
  const UI = {};
  const hudCache = {};
  let hotbarSig = '';
  let autosaveTimer = null;
  let minimapLastT = -1;

  function cacheUI() {
    const ids = [
      'game-canvas', 'vignette', 'damage-flash', 'hud', 'portrait-canvas', 'hp-fill', 'hp-text', 'hunger-fill', 'hunger-text',
      'energy-fill', 'energy-text', 'objectives-panel', 'objectives-title', 'objectives-count', 'objectives-list',
      'day-panel', 'day-icon-canvas', 'day-phase', 'day-time', 'day-cycle-fill', 'minimap-frame', 'minimap-canvas', 'minimap-region',
      'interact-prompt', 'interact-text', 'interact-fuel', 'interact-fuel-fill', 'rest-chip', 'rest-chip-text', 'hotbar', 'hotbar-caption', 'controls-hint',
      'toast-feed', 'autosave-chip', 'autosave-text', 'danger-banner', 'danger-text',
      'main-menu', 'btn-new-game', 'btn-continue', 'continue-info', 'btn-menu-settings', 'menu-save-note', 'menu-save-text', 'seed-input',
      'menu-look-canvas', 'btn-appearance', 'appearance-menu', 'appearance-preview', 'look-hair', 'look-skin', 'look-outfit', 'btn-appearance-close', 'btn-appearance-done',
      'inventory-menu', 'inv-used', 'inventory-grid', 'item-detail', 'detail-icon', 'detail-name', 'detail-type', 'detail-desc',
      'detail-stats', 'btn-use-item', 'btn-drop-item', 'detail-hint',
      'craft-menu', 'craft-owned-chip', 'craft-list',
      'quest-menu', 'quest-list', 'quest-done-chip',
      'admin-menu', 'admin-body', 'admin-god-chip',
      'pause-menu', 'pause-summary', 'btn-pause-resume', 'btn-pause-save', 'btn-pause-quests', 'btn-pause-admin', 'btn-pause-settings', 'btn-pause-menu', 'pause-save-state',
      'settings-menu', 'set-music', 'set-music-val', 'set-sfx', 'set-sfx-val', 'set-mute', 'set-shake', 'set-minimap', 'btn-fullscreen',
      'gameover-menu', 'gameover-title', 'gameover-cause', 'gameover-stats', 'btn-gameover-retry', 'btn-gameover-menu',
      'confirm-dialog', 'confirm-title', 'confirm-text', 'confirm-yes', 'confirm-no',
      'touch-controls', 'touch-joystick', 'touch-knob', 'touch-inv', 'touch-craft', 'touch-rest', 'touch-run', 'touch-use', 'touch-interact',
      'screen-fade', 'rotate-hint'
    ];
    for (const id of ids) UI[id] = document.getElementById(id);
    UI.ctx = UI['game-canvas'].getContext('2d');
  }
  function setText(el, text) { if (el && el.textContent !== text) el.textContent = text; }
  function setClass(el, cls, on) { if (el) el.classList.toggle(cls, !!on); }
  function setHidden(el, hidden) { if (el) el.classList.toggle('hidden', !!hidden); }

  // ---------- Görünüm ölçeği: düşük iç çözünürlük, CSS ile piksel keskin büyütme ----------
  function resizeView() {
    const iw = Math.max(320, window.innerWidth), ih = Math.max(240, window.innerHeight);
    const zoom = clamp(Math.round(Math.min(iw / 540, ih / 320)), 2, 4);
    View.zoom = zoom;
    View.w = Math.ceil(iw / zoom);
    View.h = Math.ceil(ih / zoom);
    const cv = UI['game-canvas'];
    if (cv && (cv.width !== View.w || cv.height !== View.h)) {
      cv.width = View.w; cv.height = View.h;
    }
    const lc = createCanvas(View.w, View.h);
    View.lightCanvas = lc; View.lightCtx = lc.getContext('2d');
    G.cam.init = false; // kamera yeni görünüme göre yeniden otursun
  }

  // ---------- HUD güncellemesi (değişen değerler için DOM'a yazılır) ----------
  function updateHud() {
    const hp = Math.max(0, Math.round(G.hp)), hunger = Math.round(G.hunger), energy = Math.round(G.energy);
    if (hudCache.hp !== hp) {
      hudCache.hp = hp;
      UI['hp-fill'].style.width = hp + '%';
      UI['hp-fill'].classList.toggle('low', hp < 26);
      setText(UI['hp-text'], `${hp} / 100`);
    }
    if (hudCache.hunger !== hunger) {
      hudCache.hunger = hunger;
      UI['hunger-fill'].style.width = hunger + '%';
      UI['hunger-fill'].classList.toggle('low', hunger < 22);
      setText(UI['hunger-text'], `${hunger} / 100`);
    }
    if (hudCache.energy !== energy) {
      hudCache.energy = energy;
      UI['energy-fill'].style.width = energy + '%';
      UI['energy-fill'].classList.toggle('low', energy < 20);
      setText(UI['energy-text'], `${energy} / 100`);
    }
    const phase = G.phase, tstr = timeString(G.time);
    if (hudCache.phase !== phase || hudCache.day !== G.day || hudCache.timeStr !== tstr) {
      hudCache.phase = phase; hudCache.day = G.day; hudCache.timeStr = tstr;
      const pi = PHASE_INFO[phase];
      setText(UI['day-phase'], pi.label);
      setText(UI['day-time'], `Gün ${G.day} · ${tstr}`);
      UI['day-panel'].classList.toggle('night', pi.cls === 'night');
      UI['day-panel'].classList.toggle('dusk', pi.cls === 'dusk');
      paintIcon(UI['day-icon-canvas'], pi.cls === 'night' ? 'moon' : 'sun');
    }
    // Günün ilerleyişi çubuğu
    const cyc = Math.round(clamp(G.time / 1440, 0, 1) * 1000) / 10;
    if (hudCache.cycle !== cyc) { hudCache.cycle = cyc; UI['day-cycle-fill'].style.width = cyc + '%'; }
    // Vinyet sınıfları
    const vcls = G.hp < 28 && G.mode === 'playing' ? 'low-hp' : (G.resting && G.mode === 'playing' ? 'resting' : '');
    if (hudCache.vcls !== vcls) {
      hudCache.vcls = vcls;
      UI.vignette.classList.toggle('low-hp', vcls === 'low-hp');
      UI.vignette.classList.toggle('resting', vcls === 'resting');
    }
  }
  /** HUD önbelleğini sıfırlar (yeni oyun / yükleme sonrası zorunlu yenileme). */
  function resetHudCache() {
    for (const k of Object.keys(hudCache)) delete hudCache[k];
    hudCache.phase = '__'; hudCache.day = -1; hudCache.timeStr = '';
  }

  // ---------- Hızlı eşya çubuğu ----------
  function getHotbarSlots() {
    const out = [];
    const seenTools = new Set();
    for (const id of HOTBAR_PRIORITY) {
      const it = ITEMS[id];
      if (!it) continue;
      // Aynı alet türünün yalnızca en iyi kademesi hızlı çubuğa girer (ör. elmas balta varsa taş/altın balta gizlenir)
      if (it.tool) {
        if (seenTools.has(it.tool)) continue;
        if (!G.inv.some((s) => s && s.id === id)) continue;
        seenTools.add(it.tool);
      }
      const idx = G.inv.findIndex((s) => s && s.id === id);
      if (idx >= 0) out.push({ id, count: G.inv[idx].count, invIndex: idx });
      if (out.length >= HOTBAR_SIZE) break;
    }
    return out;
  }
  function hotbarHint(id) {
    const it = ITEMS[id];
    if (!it) return '';
    // Dokunmatik cihazlarda F tuşu yerine ekrandaki "Kullan" düğmesinin adı yazılır
    const key = document.body.classList.contains('is-touch') ? 'Kullan' : 'F';
    if (id === 'raw_fish' && nearestLitFireDist(G.px, G.py) <= 78) return `${key} ile pişir`;
    if (id === 'gold_ore') return nearestLitFireDist(G.px, G.py) <= 78 ? `${key} ile külçe dök` : 'ateş başında külçe dök';
    if (it.type === 'food') return `${key} ile ye`;
    if (it.type === 'med' || it.type === 'bomb') return `${key} ile kullan`;
    if (it.light) return G.torchOn && G.lightId === id ? `${key} ile söndür` : `${key} ile yak`;
    if (it.place) return `${key} ile önüne kur`;
    if (it.tool === 'spear') return 'seni korur';
    if (it.tool) return 'otomatik kullanılır';
    return 'üretimde kullanılır';
  }
  function renderHotbar() {
    if (!UI.hotbar) return;
    const slots = getHotbarSlots();
    const sig = slots.map((s) => s.id + ':' + s.count).join('|') + '|T' + (G.torchOn ? (G.lightId || '1') : '0');
    if (sig !== hotbarSig) {
      hotbarSig = sig;
      const bar = UI.hotbar;
      bar.innerHTML = '';
      for (let i = 0; i < HOTBAR_SIZE; i++) {
        const s = slots[i];
        const b = document.createElement('button');
        b.type = 'button';
        b.className = 'hotbar-slot' + (s ? '' : ' slot-empty');
        b.dataset.index = String(i);
        b.setAttribute('aria-label', s ? `${i + 1}. yuva: ${ITEMS[s.id].name}` : `${i + 1}. yuva: boş`);
        b.appendChild(makeIconCanvas(s ? s.id : 'wood', 36, 36, 'slot-icon'));
        const key = document.createElement('span'); key.className = 'slot-key'; key.textContent = String(i + 1); b.appendChild(key);
        const cnt = document.createElement('span'); cnt.className = 'slot-count' + (s && s.count > 1 ? '' : ' single');
        cnt.textContent = s ? String(s.count) : ''; b.appendChild(cnt);
        if (s && ITEMS[s.id].light && G.torchOn && G.lightId === s.id) { const bd = document.createElement('span'); bd.className = 'slot-badge'; b.appendChild(bd); }
        b.addEventListener('click', () => {
          if (G.mode !== 'playing' || G.modal) return;
          G.hotIndex = i; Sound.unlock(); Sound.play('ui'); updateHotbarSelection(slots);
        });
        bar.appendChild(b);
      }
    }
    updateHotbarSelection(slots);
  }
  function updateHotbarSelection(slots = getHotbarSlots()) {
    if (!UI.hotbar) return;
    if (G.hotIndex >= slots.length) G.hotIndex = Math.max(0, slots.length - 1);
    if (G.hotIndex < 0) G.hotIndex = 0;
    const children = UI.hotbar.children;
    for (let i = 0; i < children.length; i++) children[i].classList.toggle('selected', i === G.hotIndex);
    const s = slots[G.hotIndex];
    const caption = s ? `${ITEMS[s.id].name} · ${hotbarHint(s.id)}` : 'Hızlı eşya çubuğu boş — kaynak topla';
    setText(UI['hotbar-caption'], caption);
  }
  function selectedHotbarEntry() {
    const slots = getHotbarSlots();
    return slots[clamp(G.hotIndex, 0, Math.max(0, slots.length - 1))] || null;
  }

  // ---------- Etkileşim ipucu ----------
  function updatePromptUI() {
    const t = G.interactTarget;
    const show = !!t && G.mode === 'playing' && !G.modal && !G.submodal;
    if (!show) {
      if (G.promptVisible) { G.promptVisible = false; UI['interact-prompt'].classList.add('hidden'); }
      return;
    }
    if (!G.promptVisible || G.promptText !== t.promptText) {
      G.promptVisible = true; G.promptText = t.promptText;
      UI['interact-text'].textContent = t.promptText;
      UI['interact-prompt'].classList.remove('hidden');
    }
    // Kamp ateşi hedefinde yakıt barı gösterilir
    const isFire = t.kind === 'fire';
    UI['interact-fuel'].classList.toggle('hidden', !isFire);
    if (isFire) {
      const pct = clamp(t.struct.fuel / fireMaxFuel(t.struct), 0, 1) * 100;
      UI['interact-fuel-fill'].style.width = pct + '%';
      UI['interact-fuel-fill'].classList.toggle('low', pct < 25);
    }
    const sx = Math.round((t.promptX - G.renderCamX) * View.zoom);
    const sy = Math.round((t.promptY - G.renderCamY) * View.zoom);
    UI['interact-prompt'].style.left = clamp(sx, 70, window.innerWidth - 70) + 'px';
    UI['interact-prompt'].style.top = clamp(sy, 44, window.innerHeight - 120) + 'px';
  }

  // ---------- Dinlenme göstergesi ----------
  function updateRestChip() {
    const show = G.mode === 'playing' && G.resting && !G.modal && !G.submodal;
    UI['rest-chip'].classList.toggle('hidden', !show);
    if (!show) return;
    let txt = 'Dinleniyorsun · Enerji yenileniyor';
    if (G.restBonus) {
      // Can yenilenmesi yalnızca yanan kamp ateşi veya barınak yakınında olur
      txt = G.restSource === 'shelter'
        ? 'Barınakta dinleniyorsun · Can ve enerji yenileniyor'
        : 'Kamp ateşi yanında dinleniyorsun · Can ve enerji yenileniyor';
    }
    setText(UI['rest-chip-text'], txt);
  }

  /** Dokunmatik cihazlarda metinlerdeki klavye kısayollarını ekran düğmelerinin adıyla değiştirir. */
  function touchText(s) {
    if (!document.body.classList.contains('is-touch')) return s;
    return String(s)
      .replace(/R tuşunu basılı tut \(dokunmatikte Dinlen\)/g, 'Dinlen düğmesini basılı tut')
      .replace(/F ile/g, 'Kullan ile')
      .replace(/E ile/g, 'E düğmesiyle')
      .replace(/R ile/g, 'Dinlen ile')
      .replace(/\(C\)/g, '(Üret)')
      .replace(/\(I\)/g, '(Çanta)');
  }

  // ---------- Bildirimler ----------
  function toast(text, icon = 'leaf', type = 'good', duration = 3000) {
    const feed = UI['toast-feed'];
    if (!feed) return;
    while (feed.children.length >= 5) feed.removeChild(feed.firstElementChild);
    const el = document.createElement('div');
    el.className = 'toast ' + type;
    el.appendChild(makeIconCanvas(ITEMS[icon] ? icon : (UI_ICON_DEFS[icon] ? icon : 'leaf'), 24, 24));
    const sp = document.createElement('span'); sp.textContent = touchText(text); el.appendChild(sp);
    feed.appendChild(el);
    setTimeout(() => {
      el.classList.add('out');
      setTimeout(() => { if (el.parentNode) el.parentNode.removeChild(el); }, 330);
    }, duration);
  }
  function showAutosaveChip(text) {
    const chip = UI['autosave-chip'];
    if (!chip) return;
    setText(UI['autosave-text'], text);
    chip.classList.remove('hidden', 'out');
    clearTimeout(autosaveTimer);
    autosaveTimer = setTimeout(() => {
      chip.classList.add('out');
      autosaveTimer = setTimeout(() => { chip.classList.add('hidden'); chip.classList.remove('out'); }, 380);
    }, 2000);
  }
  function updateDangerBanner() {
    let text = '';
    if (G.mode === 'playing' && G.phase === 'night' && G.creatures.length > 0) {
      const safe = isPlayerProtected();
      let nearest = 9999;
      for (const c of G.creatures) nearest = Math.min(nearest, dist(c.x, c.y, G.px, G.py));
      if (!safe && nearest < 74) text = 'Gölge Dişi peşinde! Koşarak uzaklaş!';
      else if (safe) text = 'Kamp ateşi seni koruyor — Gölge Dişleri uzak duruyor.';
      else text = `Gölge Dişleri pusuda... (${G.creatures.length})`;
    }
    if (text !== G.dangerText) {
      G.dangerText = text;
      if (text) { setText(UI['danger-text'], text); UI['danger-banner'].classList.remove('hidden'); }
      else UI['danger-banner'].classList.add('hidden');
    }
  }

  // ---------- Mini harita (oyun içi, oyuncu merkezli) ----------
  function renderMinimap() {
    const cv = UI['minimap-canvas'], world = G.world;
    if (!cv || !world || !world.minimapCanvas) return;
    const g = cv.getContext('2d');
    g.imageSmoothingEnabled = false;
    const dw = cv.width, dh = cv.height;
    const srcW = 108, srcH = srcW * dh / dw;
    const map = world.minimapCanvas, mapW = map.width;
    const scale = mapW / WORLD_PX; // dünya px → kaynak harita px
    const sx = clamp(G.px * scale - srcW / 2, 0, mapW - srcW);
    const sy = clamp(G.py * scale - srcH / 2, 0, mapW - srcH);
    g.clearRect(0, 0, dw, dh);
    g.fillStyle = '#0c1712'; g.fillRect(0, 0, dw, dh);
    g.save();
    g.beginPath();
    if (g.roundRect) g.roundRect(0, 0, dw, dh, 7); else g.rect(0, 0, dw, dh);
    g.clip();
    g.drawImage(map, sx, sy, srcW, srcH, 0, 0, dw, dh);
    const toMap = (wx, wy) => [(wx * scale - sx) / srcW * dw, (wy * scale - sy) / srcH * dh];
    // Yapılar
    for (const s of G.structures) {
      const [mx, my] = toMap(s.x, s.y);
      if (mx < -12 || my < -12 || mx > dw + 12 || my > dh + 12) continue;
      if (s.id === 'campfire') {
        if (s.lit) {
          const rr = 10 + Math.sin(G.t * 5 + s.x) * 1.5;
          const grd = g.createRadialGradient(mx, my, 0, mx, my, rr);
          grd.addColorStop(0, 'rgba(255,170,70,0.6)'); grd.addColorStop(1, 'rgba(255,150,50,0)');
          g.fillStyle = grd; g.fillRect(mx - rr, my - rr, rr * 2, rr * 2);
        }
        g.fillStyle = '#2a1b11'; g.beginPath(); g.arc(mx, my, 3.6, 0, Math.PI * 2); g.fill();
        g.fillStyle = s.lit ? '#ff9a3c' : '#6b6b6b'; g.beginPath(); g.arc(mx, my, 2.3, 0, Math.PI * 2); g.fill();
        g.fillStyle = s.lit ? '#ffe58a' : '#8a8a8a'; g.fillRect(mx - 1, my - 1, 1.6, 1.6);
      } else {
        g.fillStyle = '#2a1b11'; g.fillRect(mx - 5, my - 4, 10, 8);
        g.fillStyle = '#d9b36a'; g.fillRect(mx - 4, my - 4, 8, 3);
        g.fillStyle = '#efe2c4'; g.fillRect(mx - 1, my - 1, 2, 3);
      }
    }
    // Yaratıklar
    for (const c of G.creatures) {
      const [mx, my] = toMap(c.x, c.y);
      const r = 2.6 + Math.sin(G.t * 7 + (c.seed || 0)) * 0.6;
      g.fillStyle = 'rgba(255,70,90,0.28)'; g.beginPath(); g.arc(mx, my, r + 3.4, 0, Math.PI * 2); g.fill();
      g.fillStyle = '#ff4f6d'; g.beginPath(); g.arc(mx, my, r, 0, Math.PI * 2); g.fill();
      g.fillStyle = '#ffd9cf'; g.fillRect(mx - 1, my - 1, 1.8, 1.8);
    }
    // Simgesel noktalar
    if (world.landmarkSeeds) for (const L of world.landmarkSeeds) {
      const [mx, my] = toMap(L.x, L.y);
      if (mx < 3 || my < 3 || mx > dw - 3 || my > dh - 3) continue;
      g.save(); g.translate(mx, my); g.rotate(Math.PI / 4);
      g.fillStyle = L.kind === 'ancient' ? '#8fe07a' : '#c9d2d5';
      g.fillRect(-2.6, -2.6, 5.2, 5.2);
      g.strokeStyle = '#0b120d'; g.lineWidth = 1.4; g.strokeRect(-2.6, -2.6, 5.2, 5.2);
      g.restore();
    }
    // Oyuncu oku (bakış yönüne döner)
    const [pmx, pmy] = toMap(G.px, G.py);
    const ang = G.dir === 'up' ? -Math.PI / 2 : G.dir === 'down' ? Math.PI / 2 : G.dir === 'left' ? Math.PI : 0;
    g.save(); g.translate(pmx, pmy);
    const pr = 5 + Math.sin(G.t * 4) * 0.8;
    g.strokeStyle = 'rgba(255,255,255,0.35)'; g.lineWidth = 1.4;
    g.beginPath(); g.arc(0, 0, pr + 2.2, 0, Math.PI * 2); g.stroke();
    g.rotate(ang);
    g.fillStyle = 'rgba(0,0,0,0.55)'; g.beginPath(); g.arc(0, 0, 5.6, 0, Math.PI * 2); g.fill();
    g.fillStyle = '#ffffff'; g.strokeStyle = '#0a120d'; g.lineWidth = 2.2; g.lineJoin = 'round';
    g.beginPath(); g.moveTo(7, 0); g.lineTo(-4.6, -4.8); g.lineTo(-2, 0); g.lineTo(-4.6, 4.8); g.closePath();
    g.stroke(); g.fill();
    g.restore();
    g.restore();
  }
  function refreshRegionLabel(force = false) {
    const reg = regionNameAt(G.px, G.py);
    if (force || reg !== G.region) {
      G.region = reg;
      setText(UI['minimap-region'], reg);
      // Keşfedilen bölgeler "Orman Kaşifi" görevinde sayılır
      if (G.mode === 'playing' && G.world) { noteQuestRegion(reg); updateTasksUI(); }
    }
  }
  function setPauseSaveState(text, cls = '') {
    const el = UI['pause-save-state'];
    if (!el) return;
    el.textContent = text;
    el.classList.remove('saved', 'error');
    if (cls) el.classList.add(cls);
  }

  // ---------- Görev paneli ve tarif kilitleri ----------
  function questById(id) { return QUESTS.find((q) => q.id === id) || null; }
  function questDone(id) { return !!(G.quests && G.quests.done[id]); }
  /** Görevin anlık ilerlemesi: sayaçlar olaylarla, gün/üretim/bölge canlı değerlerle ölçülür. */
  function questValue(q) {
    if (!q) return 0;
    const prog = G.quests.prog[q.counter] || 0;
    // Bazı görevler sayaç tutmasa da elde olanlardan anlaşılır (eski kayıtlar / yönetici hileleri için)
    switch (q.counter) {
      case 'day': return G.day;
      case 'crafted': return G.stats.crafted;
      case 'region': return G.quests.regions.length;
      case 'wood': return Math.max(prog, G.stats.wood || 0);
      case 'stone': return Math.max(prog, G.stats.stone || 0);
      case 'axe': return Math.max(prog, hasItem('stone_axe') ? 1 : 0);
      case 'campfire': return Math.max(prog, G.structures.some((s) => s.id === 'campfire' && !s.starter) ? 1 : 0);
      case 'shelter': return Math.max(prog, G.structures.some((s) => s.id === 'shelter') ? 1 : 0);
      case 'cooked_fish': return Math.max(prog, hasItem('cooked_fish') ? 1 : 0);
      case 'dawn': return Math.max(prog, G.day >= 2 ? 1 : 0);
      // Altın / elmas zinciri: sayaç tutulmamış eski kayıtlarda ve yönetici hediyelerinde envanterden de anlaşılır
      case 'gold_ore': return Math.max(prog, countItem('gold_ore') + countItem('gold_bar') * 2);
      case 'gold_bar': return Math.max(prog, countItem('gold_bar') + GOLD_TOOL_IDS.filter(hasItem).length * 2);
      case 'gold_tools': return Math.max(prog, GOLD_TOOL_IDS.filter(hasItem).length);
      case 'diamond': return Math.max(prog, countItem('diamond') + DIAMOND_TOOL_IDS.filter(hasItem).length * 2);
      case 'diamond_tools': return Math.max(prog, DIAMOND_TOOL_IDS.filter(hasItem).length);
      default: return prog;
    }
  }
  function questEvent(key, n = 1) {
    if (!key || n <= 0) return;
    G.quests.prog[key] = (G.quests.prog[key] || 0) + n;
  }
  function noteQuestRegion(name) {
    if (!name || G.quests.regions.includes(name)) return;
    G.quests.regions.push(name);
  }
  function isRecipeUnlocked(r) { return !r.quest || questDone(r.quest); }
  /** Tamamlanan görevleri işler: ödülü verir, yeni tarifleri açar ve duyurur. */
  function checkQuests(announce = true) {
    let changed = false;
    for (const q of QUESTS) {
      if (G.quests.done[q.id]) continue;
      if (questValue(q) < q.target) continue;
      G.quests.done[q.id] = true;
      changed = true;
      for (const [iid, n] of q.reward || []) addItem(iid, n, true);
      if (announce) {
        const names = q.unlocks.map((id) => (RECIPES.find((r) => r.id === id) || {}).name).filter(Boolean).join(', ');
        Sound.play('task');
        toast(`Görev tamamlandı: ${q.title}` + (names ? ` · Yeni tarif: ${names}` : ''), 'leaf', 'good', 5200);
      }
    }
    if (changed) {
      onInventoryChanged();
      if (announce && G.mode === 'playing') spawnCraftSparkles(G.px, G.py - 20);
    }
  }
  function updateTasksUI(announce = true) {
    checkQuests(announce);
    // Gece bekleme ipucu: ilk görevlerin çoğu bitince gündüz kulübede akşamı bekleyebileceğini bir kez hatırlat
    if (!G.hintNightWait && G.mode === 'playing' && !G.quests.done.first_night && G.phase === 'day') {
      const earlyDone = ['first_steps', 'solid_ground', 'light_night', 'craft_axe', 'gatherer'].filter((id) => G.quests.done[id]).length;
      if (earlyDone >= 3) {
        G.hintNightWait = true;
        toast('İpucu: Kulübeye git ve E ile akşamı bekle; gece olunca aynı yerden sabaha kadar uyuyabilirsin.', 'moon', 'info', 5600);
      }
    }
    const list = UI['objectives-list'];
    if (!list) return;
    const doneCount = QUESTS.filter((q) => G.quests.done[q.id]).length;
    setText(UI['objectives-count'], `${doneCount}/${QUESTS.length}`);
    list.innerHTML = '';
    // Panelde sıradaki en fazla üç görev gösterilir; tamamlanınca yenisi kayar
    const active = QUESTS.filter((q) => !G.quests.done[q.id]).slice(0, 3);
    for (const q of active) {
      const li = document.createElement('li');
      li.title = q.title;
      const box = document.createElement('span'); box.className = 'task-box';
      const txt = document.createElement('span'); txt.className = 'task-text'; txt.textContent = q.goal;
      const cnt = document.createElement('span'); cnt.className = 'task-count';
      cnt.textContent = `(${Math.min(questValue(q), q.target)}/${q.target})`;
      li.appendChild(box); li.appendChild(txt); li.appendChild(cnt);
      list.appendChild(li);
    }
    if (!active.length) {
      const li = document.createElement('li'); li.className = 'done';
      const box = document.createElement('span'); box.className = 'task-box';
      const txt = document.createElement('span'); txt.className = 'task-text'; txt.textContent = 'Tüm görevler tamamlandı!';
      li.appendChild(box); li.appendChild(txt);
      list.appendChild(li);
    }
    UI['objectives-panel'].classList.toggle('complete', active.length === 0);
  }

  // ---------- Envanter yardımcıları ----------
  function countItem(id) {
    let n = 0;
    for (const s of G.inv) if (s && s.id === id) n += s.count;
    return n;
  }
  function hasItem(id) { return G.inv.some((s) => s && s.id === id); }
  function onInventoryChanged() {
    renderHotbar();
    if (G.modal === 'inventory') renderInventory();
    if (G.modal === 'craft') renderCraft();
  }
  /** Envantere ekler; sığmayan miktarı döndürür (0 = tamamı eklendi). */
  function addItem(id, count = 1, silent = false) {
    const item = ITEMS[id];
    if (!item || count <= 0) return count;
    let left = count;
    for (let i = 0; i < MAX_INV && left > 0; i++) {
      const s = G.inv[i];
      if (s && s.id === id && s.count < item.stack) {
        const add = Math.min(item.stack - s.count, left);
        s.count += add; left -= add;
      }
    }
    for (let i = 0; i < MAX_INV && left > 0; i++) {
      if (!G.inv[i]) {
        const add = Math.min(item.stack, left);
        G.inv[i] = { id, count: add }; left -= add;
      }
    }
    if (left < count && !silent) onInventoryChanged();
    return left;
  }
  /** Envanterden siler; silinen miktarı döndürür. */
  function removeItem(id, count = 1) {
    let left = count;
    for (let i = MAX_INV - 1; i >= 0 && left > 0; i--) {
      const s = G.inv[i];
      if (!s || s.id !== id) continue;
      const take = Math.min(s.count, left);
      s.count -= take; left -= take;
      if (s.count <= 0) G.inv[i] = null;
    }
    return count - left;
  }

  // ---------- Envanter penceresi ----------
  function renderInventory() {
    const grid = UI['inventory-grid'];
    if (!grid) return;
    setText(UI['inv-used'], String(G.inv.filter(Boolean).length));
    if (G.invSel < 0 || G.invSel >= MAX_INV || !G.inv[G.invSel]) {
      const first = G.inv.findIndex(Boolean);
      G.invSel = first >= 0 ? first : -1;
    }
    grid.innerHTML = '';
    for (let i = 0; i < MAX_INV; i++) {
      const s = G.inv[i];
      const b = document.createElement('button');
      b.type = 'button';
      b.className = 'inv-slot' + (s ? '' : ' empty') + (i === G.invSel ? ' selected' : '');
      b.dataset.slot = String(i);
      if (s) {
        b.setAttribute('aria-label', `${ITEMS[s.id].name} x${s.count}`);
        b.appendChild(makeIconCanvas(s.id, 43, 43, 'slot-icon'));
        const cnt = document.createElement('span');
        cnt.className = 'slot-count' + (s.count > 1 ? '' : ' single');
        cnt.textContent = s.count > 1 ? String(s.count) : '';
        b.appendChild(cnt);
        if (ITEMS[s.id].light && G.torchOn && G.lightId === s.id) { const bd = document.createElement('span'); bd.className = 'slot-badge'; b.appendChild(bd); }
        b.addEventListener('click', () => { G.invSel = i; Sound.play('ui'); renderInventory(); });
      } else {
        b.addEventListener('click', () => { G.invSel = i; renderInventory(); });
      }
      grid.appendChild(b);
    }
    renderItemDetail();
  }
  function renderItemDetail() {
    const s = (G.invSel >= 0 && G.invSel < MAX_INV) ? G.inv[G.invSel] : null;
    const icon = UI['detail-icon'];
    if (!s) {
      icon.getContext('2d').clearRect(0, 0, icon.width, icon.height);
      setText(UI['detail-name'], 'Bir eşya seç');
      setText(UI['detail-type'], 'Yuva boş');
      setText(UI['detail-desc'], 'Envanterindeki bir eşyanın üzerine tıklayarak özelliklerini incele. Yiyecekleri buradan tüketebilir, alet ve yapıları hızlı çubuktan kullanabilirsin.');
      UI['detail-stats'].innerHTML = '';
      UI['btn-use-item'].disabled = true; UI['btn-use-item'].textContent = 'Kullan';
      UI['btn-drop-item'].disabled = true;
      setText(UI['detail-hint'], '');
      return;
    }
    const it = ITEMS[s.id];
    paintIcon(icon, s.id);
    setText(UI['detail-name'], it.name);
    setText(UI['detail-type'], ITEM_TYPE_LABELS[it.type] || 'Eşya');
    setText(UI['detail-desc'], touchText(it.desc));
    const stats = [['Adet', `${s.count}${it.stack > 1 ? ' / ' + it.stack : ''}`]];
    if (it.hunger) stats.push(['Açlık', `+${it.hunger}`]);
    if (it.heal) stats.push(['Can', `+${it.heal}`]);
    if (it.energy) stats.push(['Enerji', `+${it.energy}`]);
    // Alet istatistikleri kademeye göre dinamik yazılır (1 taş, 2 altın, 3 elmas)
    const tier = it.tier || 1;
    if (it.tool === 'axe') { stats.push(['Kesim hızı', TOOL_TIER_SPEED_LABELS[tier] || 'Hızlı']); stats.push(['Ekstra odun', `+${TOOL_TIER_BONUS[tier] || 1} / vuruş`]); }
    if (it.tool === 'pickaxe') {
      stats.push(['Kırma hızı', TOOL_TIER_SPEED_LABELS[tier] || 'Hızlı']);
      stats.push(['Ekstra taş', `+${TOOL_TIER_BONUS[tier] || 1} / vuruş`]);
      stats.push(['Altın damarı', 'Kazılabilir']);
      stats.push(['Elmas damarı', tier >= 2 ? 'Kazılabilir' : 'Altın Kazma gerekir']);
    }
    if (it.tool === 'knife') { stats.push(['Toplama hızı', TOOL_TIER_SPEED_LABELS[tier] || 'Hızlı']); stats.push(['Ekstra lif', `+${TOOL_TIER_BONUS[tier] || 1} / vuruş`]); }
    if (it.tool === 'spear') { stats.push(['Hasar azaltma', `-${it.defense || 0}`]); stats.push(['Saldırı hasarı', `${it.attack || 0}`]); }
    if (s.id === 'gold_ore') stats.push(['Döküm', '2 cevher + 1 odun (ateş)']);
    if (s.id === 'gold_bar') stats.push(['Kullanım', 'Altın ve elmas aletler']);
    if (s.id === 'diamond') stats.push(['Kullanım', 'Elmas aletler']);
    if (it.place) stats.push(['Kullanım', touchText('Hızlı çubukta seç, F ile kur')]);
    if (it.light) { stats.push(['Menzil', `${it.light} px`]); stats.push(['Durum', G.torchOn && G.lightId === s.id ? 'Yanıyor' : 'Sönük']); }
    const ds = UI['detail-stats'];
    ds.innerHTML = '';
    for (const [k, v] of stats) {
      const d = document.createElement('div'); d.className = 'detail-stat';
      const sp = document.createElement('span'); sp.textContent = k;
      const b = document.createElement('b'); b.textContent = v;
      d.appendChild(sp); d.appendChild(b); ds.appendChild(d);
    }
    const smeltSel = s.id === 'gold_ore';
    const canUse = it.type === 'food' || it.type === 'med' || it.type === 'bomb' || !!it.light || smeltSel;
    const lit = G.torchOn && G.lightId === s.id;
    UI['btn-use-item'].disabled = !canUse;
    UI['btn-use-item'].textContent = it.type === 'food' ? (it.energy ? 'İç' : 'Ye') : (it.type === 'med' || it.type === 'bomb') ? 'Kullan' : (it.light ? (lit ? 'Söndür' : 'Yak') : smeltSel ? 'Külçe Dök' : 'Kullan');
    UI['btn-drop-item'].disabled = false;
    setText(UI['detail-hint'], canUse
      ? (smeltSel ? 'Yanan bir ateşin yanındayken 2 Altın Cevheri + 1 Odun ile Altın Külçe döker.'
        : it.type === 'food' ? 'Yemek açlığını azaltır ve canını yeniler.'
        : it.type === 'med' ? 'Yaralarını sarar ve canını yeniler.'
        : it.type === 'bomb' ? 'Yakındaki Gölge Dişlerini ürkütüp uzaklaştırır.'
        : 'Gece çevreni aydınlatır; süresi sınırsızdır.')
      : touchText('Bu eşyayı hızlı çubuktan seçip F ile kullan.'));
  }

  // ---------- Üretim penceresi ----------
  function renderCraft() {
    const list = UI['craft-list'];
    if (!list) return;
    setText(UI['craft-owned-chip'], `${G.stats.crafted} eşya üretildi`);
    const hasSpace = G.inv.some((s) => !s);
    list.innerHTML = '';
    for (const r of RECIPES) {
      const owned = !!r.unique && hasItem(r.id);
      const enough = r.needs.every(([id, n]) => countItem(id) >= n);
      // Görevi tamamlanmamış tarifler kilitli görünür; sahip olunan eşya kilitten önce gelir
      const lockQuest = !owned && r.quest && !questDone(r.quest) ? questById(r.quest) : null;
      const craftable = !lockQuest && !owned && enough && hasSpace;
      const card = document.createElement('div');
      card.className = 'recipe-card' + (craftable ? ' craftable' : '') + (owned ? ' owned' : '') + (lockQuest ? ' locked' : '');
      const iconWrap = document.createElement('div'); iconWrap.className = 'recipe-icon';
      iconWrap.appendChild(makeIconCanvas(r.id, 42, 42));
      card.appendChild(iconWrap);
      const info = document.createElement('div'); info.className = 'recipe-info';
      const head = document.createElement('div'); head.className = 'recipe-head';
      const name = document.createElement('div'); name.className = 'recipe-name'; name.textContent = r.name; head.appendChild(name);
      const tag = document.createElement('span'); tag.className = 'recipe-tag'; tag.textContent = lockQuest ? 'Kilitli' : owned ? 'Envanterde' : r.tag; head.appendChild(tag);
      info.appendChild(head);
      const desc = document.createElement('p'); desc.className = 'recipe-desc'; desc.textContent = r.desc; info.appendChild(desc);
      const needs = document.createElement('div'); needs.className = 'recipe-needs';
      for (const [id, n] of r.needs) {
        const have = countItem(id);
        const chip = document.createElement('span');
        chip.className = 'need-chip ' + (have >= n ? 'ok' : 'missing');
        chip.title = ITEMS[id].name;
        chip.appendChild(makeIconCanvas(id, 18, 18));
        const tt = document.createElement('span'); tt.textContent = `${have}/${n}`; chip.appendChild(tt);
        needs.appendChild(chip);
      }
      info.appendChild(needs);
      if (lockQuest) {
        // Kilidin hangi görevle açılacağını ve ilerlemeyi göster
        const lock = document.createElement('div'); lock.className = 'recipe-lock';
        lock.appendChild(makeIconCanvas('lock', 16, 16));
        const lt = document.createElement('span');
        lt.textContent = `Görev: ${lockQuest.title} (${Math.min(questValue(lockQuest), lockQuest.target)}/${lockQuest.target})`;
        lock.appendChild(lt);
        info.appendChild(lock);
      }
      const btn = document.createElement('button');
      btn.type = 'button'; btn.className = 'btn btn-primary btn-small';
      if (lockQuest) { btn.disabled = true; btn.textContent = 'Görevle Açılır'; }
      else if (owned) { btn.disabled = true; btn.textContent = 'Üretildi'; }
      else if (!enough) { btn.disabled = true; btn.textContent = 'Malzeme yetersiz'; }
      else if (!hasSpace) { btn.disabled = true; btn.textContent = 'Çanta dolu'; }
      else { btn.textContent = 'Üret'; btn.addEventListener('click', () => craftRecipe(r.id)); }
      info.appendChild(btn);
      card.appendChild(info);
      list.appendChild(card);
    }
  }

  // ---------- Görev günlüğü ----------
  function renderQuestLog() {
    const list = UI['quest-list'];
    if (!list) return;
    // Günlüğü açarken tamamlanabilecek görevleri de işle (ör. balta zaten envanterdeyse)
    updateTasksUI(true);
    const done = QUESTS.filter((q) => G.quests.done[q.id]).length;
    setText(UI['quest-done-chip'], `${done} / ${QUESTS.length}`);
    list.innerHTML = '';
    for (const q of QUESTS) {
      const isDone = !!G.quests.done[q.id];
      const v = Math.min(questValue(q), q.target);
      const card = document.createElement('div');
      card.className = 'quest-card ' + (isDone ? 'done' : 'active');
      const icon = document.createElement('div'); icon.className = 'quest-icon';
      icon.appendChild(makeIconCanvas(isDone ? 'leaf' : 'note', 26, 26));
      card.appendChild(icon);
      const info = document.createElement('div'); info.className = 'quest-info';
      const head = document.createElement('div'); head.className = 'quest-head';
      const name = document.createElement('span'); name.className = 'quest-name'; name.textContent = q.title; head.appendChild(name);
      const tag = document.createElement('span'); tag.className = 'quest-tag';
      tag.textContent = isDone ? 'Tamamlandı' : `${v}/${q.target}`;
      head.appendChild(tag); info.appendChild(head);
      const goal = document.createElement('p'); goal.className = 'quest-goal'; goal.textContent = q.goal; info.appendChild(goal);
      const unlocks = q.unlocks.map((id) => (RECIPES.find((r) => r.id === id) || {}).name).filter(Boolean);
      if (unlocks.length) {
        const u = document.createElement('div'); u.className = 'quest-reward';
        u.textContent = 'Açar: ' + unlocks.join(', ');
        info.appendChild(u);
      }
      const bar = document.createElement('div'); bar.className = 'quest-bar';
      const fill = document.createElement('div'); fill.className = 'quest-bar-fill';
      fill.style.width = Math.round((isDone ? 1 : v / q.target) * 100) + '%';
      bar.appendChild(fill); info.appendChild(bar);
      card.appendChild(info);
      list.appendChild(card);
    }
  }

  // ---------- Yönetici paneli ----------
  /** Yönetici panelini kurar: oyuncu, envanter, zaman, görev ve dünya hileleri. */
  function renderAdmin() {
    const body = UI['admin-body'];
    if (!body) return;
    setText(UI['admin-god-chip'], G.godMode ? 'Ölümsüzlük: Açık' : 'Ölümsüzlük: Kapalı');
    UI['admin-god-chip'].classList.toggle('on', G.godMode);
    body.innerHTML = '';
    const refresh = () => renderAdmin();
    const teleport = (x, y) => {
      G.px = clamp(x, 24, WORLD_PX - 24);
      G.py = clamp(y, 24, WORLD_PX - 24);
      G.cam.init = false;
      closeModal();
      toast('Işınlandın.', 'leaf', 'info', 1600);
    };
    const section = (title, rows) => {
      const sec = document.createElement('div'); sec.className = 'admin-section';
      const h = document.createElement('h3'); h.textContent = title; sec.appendChild(h);
      const grid = document.createElement('div'); grid.className = 'admin-grid';
      for (const [label, fn, on] of rows) {
        const b = document.createElement('button');
        b.type = 'button';
        b.className = 'btn btn-secondary btn-small admin-btn' + (on ? ' on' : '');
        b.textContent = label;
        b.addEventListener('click', () => { Sound.play('ui'); fn(); });
        grid.appendChild(b);
      }
      sec.appendChild(grid);
      body.appendChild(sec);
    };

    section('Oyuncu', [
      ['Can/Açlık/Enerji Doldur', () => {
        G.hp = 100; G.hunger = 100; G.energy = 100; G.exhausted = false;
        toast('Tüm değerler dolduruldu.', 'heart', 'good', 1800);
      }],
      [G.godMode ? 'Ölümsüzlük: Açık' : 'Ölümsüzlük: Kapalı', () => {
        G.godMode = !G.godMode;
        toast(G.godMode ? 'Ölümsüzlük açıldı.' : 'Ölümsüzlük kapatıldı.', 'heart', G.godMode ? 'good' : 'info', 1800);
        refresh();
      }, G.godMode],
      ['25 Hasar Al', () => { G.invuln = 0; damagePlayer(25); }],
      [`Hız x${G.adminSpeed}`, () => { G.adminSpeed = G.adminSpeed > 1 ? 1 : 2; refresh(); }, G.adminSpeed > 1],
      [`Zaman x${G.adminTimeScale}`, () => { G.adminTimeScale = G.adminTimeScale > 1 ? 1 : 5; refresh(); }, G.adminTimeScale > 1]
    ]);

    const lm = G.world && G.world.landmarks;
    // Maden damarına ışınlanma: o türdeki ilk aktif düğümü bulur
    const oreTeleport = (type, label) => {
      const n = G.world && G.world.nodes.find((x) => x.type === type && !x.depleted);
      if (n) teleport(n.x, n.y + 28);
      else toast(`Bu dünyada ${label} bulunamadı.`, 'warning', 'warn', 2000);
    };
    section('Işınlanma', [
      ['Açıklığa Dön', () => teleport(SPAWN_POS.x, SPAWN_POS.y)],
      ['Kulübe', () => teleport(CABIN_POS.x, CABIN_POS.y + 30)],
      ['Kadim Ağaç', () => teleport(lm ? lm.ancient.x : SPAWN_POS.x, lm ? lm.ancient.y + 42 : SPAWN_POS.y)],
      ['Taş Çember', () => teleport(lm ? lm.stones.x : SPAWN_POS.x, lm ? lm.stones.y + 42 : SPAWN_POS.y)],
      ['Altın Damarı', () => oreTeleport('gold_rock', 'altın damarı')],
      ['Elmas Damarı', () => oreTeleport('diamond_rock', 'elmas damarı')]
    ]);

    section('Envanter', [
      ['Temel Kaynaklar +20', () => {
        for (const [id, n] of [['wood', 20], ['stone', 20], ['branch', 20], ['fiber', 20], ['fruit', 20]]) addItem(id, n);
        onInventoryChanged();
        toast('Kaynaklar verildi.', 'wood', 'good', 1800);
      }],
      ['Maden Cevherleri +8', () => {
        // Altın cevheri, külçe ve elmas: yeni zinciri hızlıca denemek için
        for (const [id, n] of [['gold_ore', 8], ['gold_bar', 4], ['diamond', 6]]) addItem(id, n, true);
        onInventoryChanged(); updateTasksUI(false);
        toast('Altın cevheri, külçe ve elmas verildi.', 'gold_ore', 'good', 1800);
      }],
      ['Tüm Üretilebilirler +1', () => {
        let added = 0;
        for (const r of RECIPES) {
          const before = countItem(r.id);
          addItem(r.id, 1, true);
          if (countItem(r.id) > before) added++;
        }
        onInventoryChanged(); updateTasksUI(false);
        toast(`Tüm üretilebilir eşyalar verildi (${added}/${RECIPES.length}).`, 'leaf', 'good', 2200);
      }],
      ['Çantayı Boşalt', () => {
        G.inv = new Array(MAX_INV).fill(null);
        G.invSel = 0;
        onInventoryChanged();
        toast('Çanta boşaltıldı.', 'note', 'info', 1600);
      }]
    ]);

    // Zaman ve hava durumu: kaydırıcı + hazır saat / hava düğmeleri
    {
      const sec = document.createElement('div'); sec.className = 'admin-section';
      const h = document.createElement('h3'); h.textContent = 'Zaman ve Hava'; sec.appendChild(h);
      const row = document.createElement('div'); row.className = 'admin-slider-row';
      const inp = document.createElement('input');
      inp.type = 'range'; inp.min = '0'; inp.max = '1440'; inp.step = '5'; inp.value = String(Math.round(G.time));
      inp.setAttribute('aria-label', 'Günün saati');
      const val = document.createElement('output'); val.textContent = timeString(G.time);
      const applyTime = (m) => {
        G.time = ((m % 1440) + 1440) % 1440;
        G.darkness = darknessAt(G.time); G.phase = phaseAt(G.time); G.prevPhase = G.phase;
        inp.value = String(Math.round(G.time)); val.textContent = timeString(G.time);
      };
      inp.addEventListener('input', () => applyTime(Number(inp.value)));
      row.appendChild(inp); row.appendChild(val); sec.appendChild(row);
      const grid = document.createElement('div'); grid.className = 'admin-grid';
      const mk = (label, fn, on) => {
        const b = document.createElement('button');
        b.type = 'button'; b.className = 'btn btn-secondary btn-small admin-btn' + (on ? ' on' : '');
        b.textContent = label;
        b.addEventListener('click', () => { Sound.play('ui'); fn(); });
        grid.appendChild(b);
      };
      for (const [label, m] of [['Gündüz 08:00', 480], ['Gece 22:00', 1320], ['Şafak 06:00', 360], ['Akşam 19:00', 1140]]) {
        mk(label, () => applyTime(m), Math.abs(G.time - m) < 2);
      }
      for (const [label, type] of [['Hava: Açık', 'clear'], ['Hava: Yağmur', 'rain'], ['Hava: Sis', 'fog']]) {
        mk(label, () => {
          G.weather = { type, t: 60, fade: type === 'clear' ? 0 : 1 };
          toast('Hava durumu: ' + label.slice(6), type === 'rain' ? 'rain' : type === 'fog' ? 'eye' : 'sun', 'info', 1600);
          refresh();
        }, G.weather.type === type);
      }
      sec.appendChild(grid);
      body.appendChild(sec);
    }

    section('Görevler ve Tarifler', [
      ['Tüm Görevleri Tamamla', () => {
        for (const q of QUESTS) {
          G.quests.done[q.id] = true;
          if (q.counter === 'region') {
            while (G.quests.regions.length < q.target) G.quests.regions.push('Keşif ' + (G.quests.regions.length + 1));
          } else if (q.counter !== 'day' && q.counter !== 'crafted') {
            G.quests.prog[q.counter] = Math.max(G.quests.prog[q.counter] || 0, q.target);
          }
        }
        G.day = Math.max(G.day, 2);
        G.stats.crafted = Math.max(G.stats.crafted, 25);
        updateTasksUI(false);
        refresh();
        toast('Tüm görevler tamamlandı; tariflerin hepsi açık.', 'leaf', 'good', 2400);
      }],
      ['Görevleri Sıfırla', () => {
        G.quests = { done: {}, prog: {}, regions: [G.region] };
        G.day = 1;
        G.stats.crafted = 0;
        updateTasksUI(false);
        refresh();
        toast('Görev ilerlemesi sıfırlandı.', 'note', 'info', 2400);
      }]
    ]);

    section('Dünya ve Yaratıklar', [
      ['Yaratık Doğur', () => { if (!trySpawnCreature()) toast('Yaratık için yer bulunamadı.', 'eye', 'warn', 1800); }],
      ['Yaratıkları Temizle', () => { G.creatures.length = 0; toast('Yaratıklar temizlendi.', 'eye', 'info', 1600); }],
      ['Ateşleri Doldur', () => {
        for (const s of G.structures) if (s.id === 'campfire') { s.fuel = fireMaxFuel(s); s.lit = true; }
        toast('Tüm ateşler dolduruldu.', 'campfire', 'good', 1800);
      }],
      ['Kaynakları Yenile', () => {
        for (const n of G.world.nodes) { n.depleted = false; n.hp = n.maxHp; n.gaveBonus = false; n.respawnAt = 0; }
        toast('Tüm kaynaklar yenilendi.', 'leaf', 'good', 1800);
      }],
      ['Kamp Ateşi Ver', () => {
        addItem('campfire', 1, true);
        onInventoryChanged();
        toast('Bir kamp ateşi verildi.', 'campfire', 'good', 1800);
      }]
    ]);
  }

  // ---------- Duraklatma penceresi ----------
  function renderPause() {
    const sum = UI['pause-summary'];
    if (!sum) return;
    const cells = [
      [`${G.day}. Gün`, 'Takvim'], [timeString(G.time), 'Saat'], [G.region, 'Bölge'],
      [String(G.stats.wood), 'Toplanan Odun'], [String(G.stats.stone), 'Toplanan Taş'], [String(G.stats.crafted), 'Üretilen Eşya']
    ];
    sum.innerHTML = '';
    for (const [v, l] of cells) {
      const d = document.createElement('div'); d.className = 'summary-cell';
      const b = document.createElement('b'); b.textContent = v;
      const sp = document.createElement('span'); sp.textContent = l;
      d.appendChild(b); d.appendChild(sp); sum.appendChild(d);
    }
    setPauseSaveState('Otomatik kayıt 15 saniyede bir yapılır.', '');
  }

  // ---------- Ayarlar penceresi ----------
  function syncSettingsUI() {
    UI['set-music'].value = String(Settings.music); setText(UI['set-music-val'], String(Settings.music));
    UI['set-sfx'].value = String(Settings.sfx); setText(UI['set-sfx-val'], String(Settings.sfx));
    UI['set-mute'].setAttribute('aria-checked', Settings.muted ? 'false' : 'true');
    UI['set-shake'].setAttribute('aria-checked', Settings.shake ? 'true' : 'false');
    UI['set-minimap'].setAttribute('aria-checked', Settings.minimap ? 'true' : 'false');
    UI['minimap-frame'].classList.toggle('hidden', !Settings.minimap);
    UI['btn-fullscreen'].textContent = document.fullscreenElement ? 'Tam Ekrandan Çık' : 'Tam Ekran';
    applyAudioSettings();
  }
  /** Ses açık/kapalı durumuna göre ses seviyelerini uygular. */
  function applyAudioSettings() {
    Sound.setVolumes(Settings.muted ? 0 : Settings.music, Settings.muted ? 0 : Settings.sfx);
  }
  function openSettings(parent) {
    G.settingsParent = parent || null;
    G.submodal = 'settings';
    syncSettingsUI();
    syncScreens();
    Sound.unlock(); Sound.play('ui');
  }
  function closeSettings() {
    if (G.submodal !== 'settings') return;
    G.submodal = null;
    const parent = G.settingsParent; G.settingsParent = null;
    syncScreens();
    if (parent === 'pause' && G.modal === 'pause') renderPause();
    else if (G.mode === 'menu') refreshMenuSaveInfo();
    Sound.play('ui');
  }
  function toggleFullscreen() {
    try {
      if (!document.fullscreenElement) {
        const el = document.documentElement;
        if (el.requestFullscreen) {
          const p = el.requestFullscreen();
          if (p && p.catch) p.catch(() => toast('Tam ekran bu tarayıcıda kullanılamıyor.', 'warning', 'warn'));
        } else toast('Tam ekran bu tarayıcıda desteklenmiyor.', 'warning', 'warn');
      } else if (document.exitFullscreen) {
        const p = document.exitFullscreen();
        if (p && p.catch) p.catch(() => {});
      }
    } catch (e) { toast('Tam ekran kullanılamıyor.', 'warning', 'warn'); }
  }

  // ---------- Onay penceresi ----------
  function openConfirm({ title, text, yes = 'Evet', no = 'Vazgeç', onYes }) {
    setText(UI['confirm-title'], title || 'Emin misin?');
    setText(UI['confirm-text'], text || '');
    UI['confirm-yes'].textContent = yes;
    UI['confirm-no'].textContent = no;
    G.confirmCb = onYes || null;
    G.submodal = 'confirm';
    syncScreens();
    Sound.play('ui');
  }
  function closeConfirm(accepted) {
    if (G.submodal !== 'confirm') return;
    const cb = G.confirmCb;
    G.confirmCb = null; G.submodal = null;
    syncScreens();
    Sound.play('ui');
    if (accepted && cb) cb();
  }

  // ---------- Oyun sonu ekranı ----------
  function showGameOverScreen() {
    if (G.mode !== 'dead') return;
    G.gameoverShown = true; G.modal = 'gameover';
    setText(UI['gameover-cause'], G.deathCause === 'starve'
      ? 'Açlıktan gücün tükendi; orman seni sessizce içine aldı.'
      : 'Gölge Dişleri seni karanlıkta alt etti. Bir dahaki sefere ateşin yanından ayrılma.');
    const cells = [
      [`${G.day}. Gün`, 'Dayandığın Gün'], [formatDuration(G.stats.survived), 'Hayatta Kalma'],
      [String(G.stats.wood), 'Toplanan Odun'], [String(G.stats.stone), 'Toplanan Taş']
    ];
    const stats = UI['gameover-stats'];
    stats.innerHTML = '';
    for (const [v, l] of cells) {
      const d = document.createElement('div'); d.className = 'summary-cell';
      const b = document.createElement('b'); b.textContent = v;
      const sp = document.createElement('span'); sp.textContent = l;
      d.appendChild(b); d.appendChild(sp); stats.appendChild(d);
    }
    syncScreens();
  }

  // ---------- Ekran durumlarının tek noktadan yönetimi ----------
  function isSimRunning() { return G.mode === 'playing' && !G.modal && !G.submodal; }
  function syncScreens() {
    setHidden(UI['main-menu'], G.mode !== 'menu');
    setHidden(UI['appearance-menu'], !(G.mode === 'menu' && G.lookOpen));
    setHidden(UI.hud, G.mode !== 'playing');
    setHidden(UI['inventory-menu'], !(G.mode === 'playing' && G.modal === 'inventory'));
    setHidden(UI['craft-menu'], !(G.mode === 'playing' && G.modal === 'craft'));
    setHidden(UI['quest-menu'], !(G.mode === 'playing' && G.modal === 'quests'));
    setHidden(UI['admin-menu'], !(G.mode === 'playing' && G.modal === 'admin'));
    setHidden(UI['pause-menu'], !(G.mode === 'playing' && G.modal === 'pause'));
    setHidden(UI['settings-menu'], G.submodal !== 'settings');
    setHidden(UI['gameover-menu'], !(G.mode === 'dead' && G.modal === 'gameover' && G.gameoverShown));
    setHidden(UI['confirm-dialog'], G.submodal !== 'confirm');
    setHidden(UI['touch-controls'], G.mode !== 'playing');
    if (G.mode !== 'playing') {
      setHidden(UI['interact-prompt'], true);
      setHidden(UI['rest-chip'], true);
      G.promptVisible = false;
      if (G.dangerText) { G.dangerText = ''; setHidden(UI['danger-banner'], true); }
    }
    if (G.submodal !== 'confirm' && UI['confirm-dialog'] && !UI['confirm-dialog'].classList.contains('hidden')) setHidden(UI['confirm-dialog'], true);
  }
  function openModal(name) {
    if (G.mode !== 'playing' || G.submodal) return;
    if (G.modal === name) { closeModal(); return; }
    G.modal = name;
    G.interactHeld = false; G.restHeld = false; G.touchRest = false; G.touchRun = false;
    Keys.up = Keys.down = Keys.left = Keys.right = false; Keys.sprint = false;
    if (name === 'inventory') {
      const cur = selectedHotbarEntry();
      const first = G.inv.findIndex(Boolean);
      G.invSel = cur ? cur.invIndex : (first >= 0 ? first : -1);
      renderInventory();
    } else if (name === 'craft') renderCraft();
    else if (name === 'quests') renderQuestLog();
    else if (name === 'admin') renderAdmin();
    else if (name === 'pause') { refreshRegionLabel(true); renderPause(); }
    syncScreens();
    Sound.unlock(); Sound.play('ui');
  }
  function closeModal() {
    if (G.mode !== 'playing' || !G.modal) return;
    G.modal = null; G.submodal = null;
    syncScreens();
    Sound.play('ui');
  }

  // ---------- Ana menü kayıt bilgisi ----------
  function refreshMenuSaveInfo() {
    const save = (saveInfoCache = readSaveInfo());
    const has = !!save;
    UI['btn-continue'].disabled = !has;
    if (has) {
      const t = timeString(Number(save.time) || 0);
      setText(UI['continue-info'], `Gün ${save.day || 1} · ${t} · %${Math.round(Number(save.player.hp) || 0)} can`);
      const dt = new Date(Number(save.savedAt) || Date.now());
      const months = ['Oca', 'Şub', 'Mar', 'Nis', 'May', 'Haz', 'Tem', 'Ağu', 'Eyl', 'Eki', 'Kas', 'Ara'];
      const stamp = `${pad2(dt.getDate())} ${months[dt.getMonth()]} ${dt.getFullYear()} ${pad2(dt.getHours())}:${pad2(dt.getMinutes())}`;
      setText(UI['menu-save-text'], `Kayıt bulundu · Gün ${save.day || 1}, ${t} · ${stamp}`);
    } else {
      setText(UI['continue-info'], 'Kayıt bulunamadı');
      setText(UI['menu-save-text'], 'Henüz bir orman kaydın yok.');
    }
  }

  // ---------- Ekran geçişleri ----------
  function transitionTo(cb) {
    if (G.transitioning) return;
    G.transitioning = true;
    const fade = UI['screen-fade'];
    fade.classList.add('active');
    setTimeout(() => {
      try { cb(); } catch (err) { console.error('Geçiş hatası:', err); }
      setTimeout(() => { fade.classList.remove('active'); G.transitioning = false; }, 170);
    }, 370);
  }
  function ensurePreviewWorld() {
    if (!G.previewWorld) G.previewWorld = generateWorld(20261222);
  }
  /** Ana menüye döner: arka planda canlı orman önizlemesi çalışır. */
  function enterMenu() {
    ensurePreviewWorld();
    clearTimeout(G.gameoverTimer); G.gameoverTimer = null;
    resetRuntimeState();
    G.mode = 'menu'; G.modal = null; G.submodal = null; G.gameoverShown = false;
    G.world = G.previewWorld;
    G.seed = G.world.seed;
    // Önizlemede sıcak bir akşamüstü: güneş batmak üzere, kamp ateşi yanıyor
    G.time = 17 * 60 + 40; G.phase = phaseAt(G.time); G.prevPhase = G.phase; G.darkness = darknessAt(G.time);
    G.px = SPAWN_POS.x + 10; G.py = SPAWN_POS.y; G.dir = 'up';
    G.structures = [starterStructure()];
    G.cam.init = false;
    hotbarSig = '__';
    refreshMenuSaveInfo();
    drawLookPreviews();
    syncScreens();
  }
  /** Yeni oyun veya yüklenen kayıtla oynanış ekranına geçer. */
  function enterPlaying(isNew) {
    // Menüdeki tohum kutusu gibi bir alan odaklı kaldıysa klavye kısayollarını yutmasın
    if (document.activeElement && document.activeElement.blur) document.activeElement.blur();
    clearTimeout(G.gameoverTimer); G.gameoverTimer = null;
    G.mode = 'playing'; G.modal = null; G.submodal = null; G.gameoverShown = false; G.deathCause = '';
    G.cam.init = false; G.shake = 0;
    G.interactTarget = null; G.promptVisible = false; G.promptText = '';
    G.autoSaveWarned = false;
    hotbarSig = '__';
    resetHudCache();
    refreshRegionLabel(true);
    renderHotbar();
    updateTasksUI(false);
    syncSettingsUI();
    syncScreens();
    setHidden(UI['autosave-chip'], true); setHidden(UI['danger-banner'], true); G.dangerText = '';
    setHidden(UI['rest-chip'], true);
    G.animT = 0; G.frame = 0;
    updateHud(); updateRestChip(); updateDangerBanner();
    if (isNew) {
      toast("Bekçi Açıklığı'na hoş geldin. Kamp ateşi seni koruyor.", 'leaf', 'good', 4400);
      setTimeout(() => {
        if (G.mode !== 'playing') return;
        const touch = document.body.classList.contains('is-touch');
        toast(touch ? 'Yakındaki kaynaklarda E düğmesine bas; üretim için Üret düğmesini kullan.' : "Yakındaki kaynakları E ile topla; üretim menüsü için C'ye bas.", 'save', 'info', 4400);
      }, 1900);
    } else {
      toast(`Kayıt yüklendi · Gün ${G.day}, ${timeString(G.time)}`, 'save', 'info', 3600);
    }
  }

  // ======================================================================
  // 7) OYUNCU, HAYATTA KALMA, KAYNAK TOPLAMA, ÜRETİM
  // ======================================================================
  const Keys = { up: false, down: false, left: false, right: false, sprint: false, rest: false };
  const Touch = { joyX: 0, joyY: 0, joyId: null, joyCX: 0, joyCY: 0 };
  const DIR_VEC = { down: [0, 1], up: [0, -1], left: [-1, 0], right: [1, 0] };

  function getMoveVector() {
    let dx = 0, dy = 0;
    if (Keys.left) dx -= 1;
    if (Keys.right) dx += 1;
    if (Keys.up) dy -= 1;
    if (Keys.down) dy += 1;
    if (Touch.joyX || Touch.joyY) { dx += Touch.joyX; dy += Touch.joyY; }
    const len = Math.hypot(dx, dy);
    if (len > 1) { dx /= len; dy /= len; }
    return { x: dx, y: dy, len: Math.min(1, len) };
  }
  function addShake(amount) {
    if (!Settings.shake) return;
    G.shake = Math.min(11, G.shake + amount);
  }
  /** Oyuncunun ayak çemberi (x, y-2, r=5) bir engele değiyor mu? */
  function isPlayerBlocked(x, y) {
    const world = G.world;
    if (x < 14 || y < 18 || x > WORLD_PX - 14 || y > WORLD_PX - 12) return true;
    const cy = y - 2;
    if (waterAtPx(world, x, cy)) return true;
    if (waterAtPx(world, x - 3.6, cy) || waterAtPx(world, x + 3.6, cy)) return true;
    if (waterAtPx(world, x, cy - 3.6) || waterAtPx(world, x, cy + 4.2)) return true;
    if (circleHitsColliders(world, x, cy, 5)) return true;
    return false;
  }
  /** Eksen ayrımlı hareket: x ve y eksenleri ayrı ayrı denenerek duvar dibinde kayma sağlanır. */
  function tryMovePlayer(dx, dy) {
    let moved = false;
    if (dx !== 0) {
      const nx = G.px + dx;
      if (!isPlayerBlocked(nx, G.py)) { G.px = nx; moved = true; }
    }
    if (dy !== 0) {
      const ny = G.py + dy;
      if (!isPlayerBlocked(G.px, ny)) { G.py = ny; moved = true; }
    }
    G.px = clamp(G.px, 14, WORLD_PX - 14);
    G.py = clamp(G.py, 18, WORLD_PX - 12);
    return moved;
  }
  /** En yakın yanan ateşi ve uzaklığını döndürür (yoksa null). */
  function nearestLitFire(x, y) {
    let best = null, bd = Infinity;
    for (const s of G.structures) {
      if (s.id !== 'campfire' || !s.lit || s.fuel <= 0) continue;
      const d = Math.hypot(s.x - x, s.y - y);
      if (d < bd) { bd = d; best = s; }
    }
    return best ? { s: best, d: bd } : null;
  }
  /** En yakın yanan ateşe uzaklık (yoksa Infinity). */
  function nearestLitFireDist(x, y) {
    const n = nearestLitFire(x, y);
    return n ? n.d : Infinity;
  }
  function isPlayerProtected() {
    const n = nearestLitFire(G.px, G.py);
    if (n && n.d <= fireSafeRadius(n.s)) return true;
    // Taşınan ışık (meşale / yağ lambası) oyuncunun çevresinde küçük bir güvenli alan oluşturur
    return G.torchOn && currentLightRadius() > 0;
  }
  function nearestShelterDist(x, y) {
    let best = Infinity;
    for (const s of G.structures) {
      if (s.id !== 'shelter') continue;
      const d = Math.hypot(s.x - x, s.y - y);
      if (d < best) best = d;
    }
    return best;
  }

  // ---------- Gün / evre olayları ----------
  function onNewDay() {
    toast(`Gece yarısı geride kaldı · Gün ${G.day}`, 'moon', 'info', 3200);
    updateTasksUI();
  }
  function onPhaseChange(from, to) {
    if (to === 'dusk') {
      Sound.play('nightfall');
      toast('Güneş batıyor... Gece çökmek üzere, ateşini hazırla.', 'sun', 'warn', 4200);
    } else if (to === 'night') {
      Sound.play('howl');
      setTimeout(() => { if (G.mode === 'playing' && G.phase === 'night') Sound.play('howl'); }, 1500);
      toast('Gece çöktü! Gölge Dişleri uyanıyor — kamp ateşinin yanında kal.', 'eye', 'danger', 4800);
      G.creatureSpawnT = Math.min(G.creatureSpawnT, 2.8);
    } else if (to === 'dawn') {
      Sound.play('dawn');
      despawnCreaturesAtDawn();
      toast('Şafak söküyor... Gölge Dişleri karanlığa karışıp kayboluyor.', 'sun', 'good', 4400);
      questEvent('dawn', 1);
      updateTasksUI();
    } else if (to === 'day') {
      toast('Günaydın! Orman yeniden huzurlu; kaynak toplamak için harika bir gün.', 'sun', 'good', 3400);
    }
  }

  // ---------- Hayatta kalma sayaçları ----------
  function updateSurvival(dt, moving) {
    // Yönetici paneli: ölümsüzlük modunda tüm sayaçlar dolu kalır
    if (G.godMode) { G.hp = 100; G.hunger = 100; G.energy = 100; G.exhausted = false; }
    // Açlık yavaşça azalır; koşmak daha çok acıktırır, günler ilerledikçe hafifçe hızlanır
    let hungerRate = 0.26 * (1 + Math.min(0.35, (G.day - 1) * 0.03));
    if (G.running) hungerRate += 0.09;
    G.hunger = Math.max(0, G.hunger - hungerRate * dt);
    // Dinlenme çevresi: yanan kamp ateşi veya barınak yakını
    const nearFire = nearestLitFireDist(G.px, G.py) <= 116;
    const nearShelter = nearestShelterDist(G.px, G.py) <= SHELTER_REST_RADIUS;
    const restBonus = nearFire || nearShelter;
    if (G.resting) {
      G.energy = Math.min(100, G.energy + (restBonus ? 9.5 : 6.6) * dt);
      if (restBonus && G.hunger > 8) G.hp = Math.min(100, G.hp + 2.0 * dt);
    } else if (G.running) {
      G.energy = Math.max(0, G.energy - 9.4 * dt);
    } else {
      G.energy = Math.min(100, G.energy + 2.0 * dt);
    }
    G.restBonus = G.resting && restBonus && G.hunger > 8;
    G.restSource = !G.restBonus ? '' : (nearFire ? 'fire' : 'shelter');
    // Bitkinlik: enerji sıfırlanınca koşamazsın, 16'ya kadar dinlenince açılır
    if (!G.exhausted && G.energy <= 0.01) {
      G.exhausted = true; G.energy = 0; G.running = false;
      Sound.play('deny');
      toast('Enerjin tükendi! Dinlenmek için R tuşunu basılı tut (dokunmatikte Dinlen).', 'energy', 'warn', 3800);
    } else if (G.exhausted && G.energy >= 16) {
      G.exhausted = false;
      toast('Nefesini topladın, yeniden koşabilirsin.', 'energy', 'info', 2200);
    }
    // Açlık uyarıları
    if (G.hunger < 20 && G.hunger > 0 && !G.hungryWarned) {
      G.hungryWarned = true;
      toast('Karnın kazınıyor... Çalılardan meyve topla ve envanterden (I) ye.', 'fruit', 'warn', 3800);
    }
    if (G.hunger > 36) G.hungryWarned = false;
    // Açlık sıfırda can tükenir
    if (G.hunger <= 0) {
      G.hunger = 0;
      G.hp -= 2.8 * dt;
      G.starveWarnT -= dt;
      if (G.starveWarnT <= 0) {
        G.starveWarnT = 16;
        toast('Açlıktan canın tükeniyor! Hemen bir şeyler ye.', 'food', 'danger', 3200);
      }
      if (G.hp <= 0) { G.hp = 0; killPlayer('starve'); return; }
    } else {
      G.starveWarnT = Math.min(G.starveWarnT, 5);
    }
    if (G.hp < 28 && !G.lowHpWarned) {
      G.lowHpWarned = true;
      toast('Canın çok azaldı! Kamp ateşi yanında R ile dinlen.' + (G.hunger < 40 ? ' Karnını da doyur.' : ''), 'heart', 'danger', 4000);
    }
    if (G.hp > 45) G.lowHpWarned = false;
  }

  // ---------- Yapıların güncellenmesi ----------
  function updateStructures(dt) {
    for (const s of G.structures) {
      // Kazıklı tuzak: menziline giren yaratığa periyodik hasar verir, dayanıklılığı azalır
      if (s.id === 'trap') {
        s.cd = Math.max(0, (s.cd || 0) - dt);
        if (s.cd > 0) continue;
        const target = G.creatures.find((c) => !c.dead && dist(s.x, s.y, c.x, c.y) <= 30);
        if (target) {
          damageCreature(target, 7, s.x, s.y, false);
          s.uses -= 1;
          s.cd = 0.7;
          spawnHitSparks(s.x, s.y - 8, '#cfd8dc');
          if (s.uses <= 0) s.broken = true;
        }
        continue;
      }
      if (s.id !== 'campfire') continue;
      if (s.lit) {
        // Yağmurda ateş yakıtı daha hızlı tükenir
        const rainMul = 1 + (G.weather.type === 'rain' ? G.weather.fade * 0.9 : 0);
        s.fuel = Math.max(0, s.fuel - dt * rainMul);
        if (s.fuel <= 0) {
          s.lit = false;
          if (Math.hypot(s.x - G.px, s.y - G.py) < 280) {
            Sound.play('deny');
            toast('Kamp ateşi söndü! E ile odun ekleyip yeniden yakabilirsin.', 'campfire', 'warn', 3800);
          }
        }
      }
    }
    // Kırılan tuzakları temizle
    for (let i = G.structures.length - 1; i >= 0; i--) {
      const s = G.structures[i];
      if (!s.broken) continue;
      G.structures.splice(i, 1);
      if (dist(s.x, s.y, G.px, G.py) < 300) toast('Kazıklı tuzak kırıldı!', 'spike_trap', 'warn', 2400);
    }
  }

  /** Kaynakların yeniden belirmesini denetler (0.5 sn'de bir tarama). */
  function updateNodesRespawn(dt) {
    G.respawnT = (G.respawnT === undefined ? 0 : G.respawnT) - dt;
    if (G.respawnT > 0) return;
    G.respawnT = 0.5;
    for (const n of G.world.nodes) {
      if (!n.depleted || n.respawnAt <= 0 || G.t < n.respawnAt) continue;
      n.depleted = false; n.hp = n.maxHp; n.respawnAt = 0; n.gaveBonus = false; n.hitAt = -10;
      if (Math.abs(n.x - G.px) < View.w * 0.7 && Math.abs(n.y - G.py) < View.h * 0.7) {
        spawnNodeRespawnParticles(n);
      }
    }
  }

  // ---------- Ana oynanış güncellemesi (her karede, oyun duraklatılmamışken) ----------
  function updatePlaying(dt) {
    // Oyun içi saat: kaynak yeniden doğuşu, uyarı aralıkları ve animasyonlar bu saate göre işler
    G.t += dt;
    // 1) Zaman ve gün ışığı (yönetici paneli zaman hızını çoğaltabilir)
    G.time += dt * GAME_MIN_PER_SEC * (G.adminTimeScale || 1);
    if (G.time >= 1440) { G.time -= 1440; G.day += 1; onNewDay(); }
    G.darkness = darknessAt(G.time);
    G.phase = phaseAt(G.time);
    if (G.phase !== G.prevPhase) {
      const from = G.prevPhase;
      G.prevPhase = G.phase;
      onPhaseChange(from, G.phase);
      if (G.mode !== 'playing') return;
    }
    G.stats.survived += dt;
    // 2) Zamanlayıcılar
    G.harvestCd = Math.max(0, G.harvestCd - dt);
    G.swingT = Math.max(0, G.swingT - dt);
    G.invuln = Math.max(0, G.invuln - dt);
    G.hurtT = Math.max(0, G.hurtT - dt);
    G.attackCd = Math.max(0, G.attackCd - dt);
    G.attackT = Math.max(0, G.attackT - dt);
    G.sleepCd = Math.max(0, G.sleepCd - dt);
    G.shake = Math.max(0, G.shake - dt * 24);
    // 3) Hareket
    const mv = getMoveVector();
    const moving = mv.len > 0.06;
    G.moving = moving;
    if (moving && G.touchRest) G.touchRest = false;
    // Enerji tamamen bitene kadar koşulabilir; 0'a inince bitkinlik başlar (16'ya kadar dolunca geçer)
    const wantRun = (Keys.sprint || G.touchRun) && moving && !G.exhausted && G.energy > 0.02;
    G.running = wantRun;
    G.resting = (Keys.rest || G.touchRest) && !moving;
    if (moving) {
      const speed = (G.running ? RUN_SPEED : WALK_SPEED) * (G.adminSpeed || 1);
      tryMovePlayer(mv.x * speed * dt, mv.y * speed * dt);
      // Bakış yönü: baskın eksene göre (eşitlikte son yön korunur)
      if (Math.abs(mv.x) > Math.abs(mv.y) + 0.02) G.dir = mv.x > 0 ? 'right' : 'left';
      else if (Math.abs(mv.y) > Math.abs(mv.x) + 0.02) G.dir = mv.y > 0 ? 'down' : 'up';
      G.animT += dt * (G.running ? 12.6 : 8.2);
      G.frame = Math.floor(G.animT) % 4;
      // Ayak izlerinden yükselen minik toz
      if (Math.random() < dt * (G.running ? 12 : 7)) {
        addParticle({
          x: G.px + rnd(-4, 4), y: G.py - 1, vx: rnd(-6, 6), vy: -rnd(2, 8), life: 0.5,
          size: 1.4, color: '#c9c3a6', alpha: 0.25, drag: 1.5, grow: 2
        });
      }
    } else {
      G.frame = 0; G.animT = 0;
    }
    // 4) Hayatta kalma
    updateSurvival(dt, moving);
    if (G.mode !== 'playing') return;
    // 5) Basılı tutulan etkileşim (E) — vurma bekleme süresi dolunca tekrar vurur
    if (G.interactHeld && G.harvestCd <= 0) tryInteract();
    // 6) Yapılar, kaynaklar, yaratıklar
    updateStructures(dt);
    updateNodesRespawn(dt);
    updateGroundItems(dt);
    updateFishing(dt);
    updateWeather(dt);
    updateCreatures(dt);
    if (G.mode !== 'playing') return;
    if (G.phase === 'night') updateNightSpawns(dt);
    updateAmbient(dt);
    updateParticles(dt);
    // 7) Otomatik kayıt
    G.autosaveT -= dt;
    if (G.autosaveT <= 0) { G.autosaveT = AUTOSAVE_INTERVAL; saveGame(false); }
    // 8) Bölge etiketi ve etkileşim hedefi
    G.trackT -= dt;
    if (G.trackT <= 0) { G.trackT = 0.35; refreshRegionLabel(); }
    G.interactTarget = findInteractTarget();
  }

  // ---------- 7B) Etkileşim, kaynak toplama, eşya kullanımı, üretim ----------
  let lastFullWarn = -10;
  const ITEM_FLOAT_COLORS = {
    wood: '#e8b06a', stone: '#cfd8dc', branch: '#c79a63', fiber: '#a8e07a', fruit: '#ff8a7a',
    stone_axe: '#d7e2e6', stone_pickaxe: '#d7e2e6', campfire: '#ffb347', torch: '#ffd166', shelter: '#f0d49a',
    stone_knife: '#d7e2e6', bandage: '#f2e7d0', fruit_puree: '#ff9a7a', herbal_tea: '#a8e07a',
    lantern: '#ffd166', bonfire: '#ffb347', spear: '#d7e2e6', wooden_spear: '#d9a86a',
    spike_trap: '#b8c0c8', raw_fish: '#9fc6d6', cooked_fish: '#e8a25e',
    fishing_rod: '#d9b26a', smoke_bomb: '#aeb4b8', salve: '#8fd3a8',
    // Yeni madenler ve üst kademe aletler için yüzen yazı renkleri
    gold_ore: '#ffd24a', gold_bar: '#ffe98a', diamond: '#8fe9ff',
    gold_axe: '#ffd24a', gold_pickaxe: '#ffd24a', gold_knife: '#ffd24a', gold_lantern: '#ffe066',
    diamond_axe: '#8fe9ff', diamond_pickaxe: '#8fe9ff', diamond_knife: '#8fe9ff', diamond_spear: '#8fe9ff'
  };

  /** Envanter + görev + istatistik güncellemesiyle eşya verir. Kalan (sığmayan) miktarı döndürür. */
  function grantItem(id, count, x, y, opts = {}) {
    if (!ITEMS[id] || count <= 0) return 0;
    const left = addItem(id, count);
    const given = count - left;
    if (given > 0) {
      const label = `${ITEMS[id].name} +${given}`;
      if (!opts.quiet) addFloater(x, y, label, ITEM_FLOAT_COLORS[id] || '#ffffff');
      if (id === 'wood') G.stats.wood += given;
      else if (id === 'stone') G.stats.stone += given;
      // Toplanan kaynaklar ilgili görevin ilerlemesine yazılır
      const qc = QUEST_COUNTERS[id];
      if (qc && !opts.noTask) { questEvent(qc, given); updateTasksUI(); }
      Sound.play('pickup');
    }
    if (left > 0) {
      if (G.t - lastFullWarn > 4) {
        lastFullWarn = G.t;
        Sound.play('deny');
        toast('Çantan dolu! Envanterden (I) yer aç.', 'warning', 'warn', 2800);
      }
    }
    return left;
  }

  // ---------- Alet kademeleri (1 taş, 2 altın, 3 elmas) ----------
  /** Envanterdeki bir alet türünün en iyi kademesini döndürür: { id, tier } ya da null. */
  function bestTool(kind) {
    let best = null, bestTier = 0;
    for (const s of G.inv) {
      if (!s) continue;
      const it = ITEMS[s.id];
      if (!it || it.tool !== kind) continue;
      const tier = it.tier || 1;
      if (tier > bestTier) { bestTier = tier; best = s.id; }
    }
    return best ? { id: best, tier: bestTier } : null;
  }
  /** Envanterdeki en iyi aletin kademesi (yoksa 0). */
  function bestToolTier(kind) { const b = bestTool(kind); return b ? b.tier : 0; }
  /** Ağaç / kaya kesme aleti envanterde var mı? */
  function hasTool(kind) { return !!bestTool(kind); }
  function isTreeType(type) { return type === 'oak' || type === 'pine' || type === 'birch'; }

  /** Oyuncunun bakış yönünü hedefe çevirir. */
  function faceToward(x, y) {
    const dx = x - G.px, dy = y - G.py;
    if (Math.abs(dx) > Math.abs(dy) + 1) G.dir = dx > 0 ? 'right' : 'left';
    else if (Math.abs(dy) > 0.5) G.dir = dy > 0 ? 'down' : 'up';
  }

  /** Etkileşim menzilindeki en uygun hedefi (kaynak veya kamp ateşi) bulur. */
  function findInteractTarget() {
    const world = G.world;
    if (!world) return null;
    let best = null, bestScore = Infinity;
    // 1) Kaynak düğümleri
    const near = nodesNear(world, G.px, G.py, 86);
    for (let i = 0; i < near.length; i++) {
      const n = near[i];
      if (n.depleted) continue;
      const info = NODE_INFO[n.type];
      const d = dist(G.px, G.py, n.x, n.y);
      const reach = 27 + (info.solidR || 0) + (n.type === 'log' ? 6 : 0);
      if (d > reach) continue;
      // Bakış yönüne göre hafif öncelik: önündeki hedef daha kolay seçilir
      const dx = n.x - G.px, dy = n.y - G.py;
      const dot = dx * DIR_VEC[G.dir][0] + dy * DIR_VEC[G.dir][1];
      const score = d - clamp(dot, -10, 10) * 0.35 + (n.type === 'log' ? 4 : 0);
      if (score < bestScore) {
        bestScore = score;
        // Maden damarı için gereken kazma kademesi yoksa ipucunda hangi aletin gerektiği yazar
        let nodePrompt = info.action + ' · ' + info.label;
        if (info.pick && bestToolTier('pickaxe') < info.pick) {
          nodePrompt = `${info.label} · ${info.pick >= 2 ? 'Altın Kazma' : 'Taş Kazma'} gerekli`;
        }
        best = {
          kind: 'node', node: n, promptText: nodePrompt,
          promptX: n.x, promptY: n.y - info.promptY - 6
        };
      }
    }
    // 2) Kamp ateşleri (odun ekleme / yeniden yakma)
    for (const s of G.structures) {
      if (s.id !== 'campfire') continue;
      const d = dist(G.px, G.py, s.x, s.y);
      if (d > 38) continue;
      const score = d - 6; // ateş, aynı mesafedeki kaynaklara göre hafif öncelikli
      if (score < bestScore) {
        bestScore = score;
        let text;
        if (s.fuel <= 0.5) text = 'Yak · Odun Ekle (1 Odun)';
        else if (s.fuel >= fireMaxFuel(s) - 20) text = `${s.big ? 'Şenlik Ateşi' : 'Kamp Ateşi'} · Yakıt Dolu`;
        else text = `Odun Ekle · +75 sn (${Math.ceil(s.fuel)} sn)`;
        // Yanan ateşin başında altın cevheri varsa F ile külçe dökülebileceğini göster
        if (s.lit && s.fuel > 0.5 && countItem('gold_ore') >= 2 && countItem('wood') >= 1) text += ' · F ile Külçe Dök';
        best = { kind: 'fire', struct: s, promptText: text, promptX: s.x, promptY: s.y - 32 };
      }
    }
    // 3) Kulübe kapısı: dinlenme / geceyi atlatma
    const dc = dist(G.px, G.py, CABIN_POS.x, CABIN_POS.y + 8);
    if (dc < 78 && dc - 10 < bestScore) {
      bestScore = dc - 10;
      // Gece/şafakta sabaha kadar uyu; gündüz veya alacakaranlıkta akşamı bekleyerek geceye atla
      const asleep = G.phase === 'night' || G.phase === 'dawn';
      best = {
        kind: 'cabin',
        promptText: asleep ? 'Sabaha Kadar Uyu · Kulübe' : (G.phase === 'dusk' ? 'Geceyi Bekle · Kulübe' : 'Akşamı Bekle · Kulübe'),
        promptX: CABIN_POS.x, promptY: CABIN_POS.y - 58
      };
    }
    // 4) Su kenarında balık tutma (başka hedef yoksa)
    if (!best && !G.fishing && nearWater()) {
      best = hasItem('fishing_rod')
        ? { kind: 'fish', promptText: 'Balık Tut', promptX: G.px, promptY: G.py - 42 }
        : { kind: 'fish_need_rod', promptText: 'Balık Tut · Olta gerekli (C)', promptX: G.px, promptY: G.py - 42 };
    }
    return best;
  }

  // ---------- Kaynak düğümüne vurma ----------
  // Altın ve elmas damarları da kaya gibi kazma sesiyle çalışır
  const NODE_HIT_SOUND = { oak: 'chop', pine: 'chop', birch: 'chop', log: 'chop', rock: 'mine', gold_rock: 'mine', diamond_rock: 'mine', bush: 'rustle', fiber: 'rustle', branch: 'rustle' };
  const NODE_CHIP_COLORS = {
    oak: ['#a66c36', '#7d4d24', '#c98d4a'], pine: ['#8a5a33', '#6b4324', '#a87142'], birch: ['#e3d4b0', '#c9b58a', '#8f7a55'],
    rock: ['#b8c0c8', '#8c969e', '#dde3e8'], bush: ['#3d8a46', '#2c6b34', '#7cc35a'], fiber: ['#a3cf6a', '#7fae4b', '#d0e89a'],
    branch: ['#a0703f', '#7d562e', '#c99a63'], log: ['#9a6a3d', '#774e2a', '#c2935e'],
    gold_rock: ['#ffd24a', '#c9932b', '#fff0a0'], diamond_rock: ['#8fe9ff', '#3fa7c4', '#e6fdff']
  };

  /**
   * Kaynak düğümüne vurur. Envanterdeki en iyi alet kademesi otomatik seçilir:
   * taş (1) < altın (2) < elmas (3). Kademe arttıkça vuruş aralığı kısalır ve ek kaynak artar.
   */
  function harvestNode(node) {
    const info = NODE_INFO[node.type];
    if (!info || node.depleted) return;
    const tree = isTreeType(node.type);
    const mining = node.type === 'rock' || node.type === 'gold_rock' || node.type === 'diamond_rock';
    const pick = mining ? bestTool('pickaxe') : null;
    // Maden damarları için gereken en düşük kazma kademesi (gold_rock: 1 taş, diamond_rock: 2 altın)
    if (info.pick && (!pick || pick.tier < info.pick)) {
      Sound.play('deny');
      const req = info.pick >= 2 ? 'Altın Kazma' : 'Taş Kazma';
      toast(`${info.label} için ${req} gerekir. Kazmanı yükseltmek için C'yi aç.`, 'stone_pickaxe', 'warn', 2800);
      return;
    }
    const axe = tree ? bestTool('axe') : null;
    const knife = (node.type === 'bush' || node.type === 'fiber') ? bestTool('knife') : null;
    const useAxe = !!axe, usePick = mining && !!pick, useKnife = !!knife;
    const tool = useAxe ? 'axe' : usePick ? 'pickaxe' : useKnife ? 'knife' : (tree || mining || node.type === 'log') ? 'hand' : 'gather';
    // Görsel sallamada alet kademesi (altın/elmas aletler daha parlak çizilir)
    const swingTier = useAxe ? axe.tier : usePick ? pick.tier : useKnife ? knife.tier : 0;
    faceToward(node.x, node.y);
    G.swingT = 0.24; G.swingTool = tool; G.swingTier = swingTier;
    G.harvestCd = swingTier ? TOOL_TIER_SPEED[swingTier] : (node.type === 'bush' || node.type === 'fiber' || node.type === 'branch' ? 0.34 : 0.44);
    node.hitT = 0.22; // görsel sarsıntı süresi
    node.hp -= 1;
    const cy = node.y - (tree ? 22 : 10);
    spawnHarvestChips(node.x, cy, NODE_CHIP_COLORS[node.type] || ['#c9b384']);
    const sx = node.x, sy = cy - 8;

    if (tree) {
      // Balta kademesi başına +1 odun (taş +1, altın +2, elmas +3)
      grantItem('wood', 1 + (useAxe ? TOOL_TIER_BONUS[axe.tier] || 1 : 0), sx, sy);
      if (!node.gaveBonus) {
        node.gaveBonus = true;
        // İlk kesimde ağaçtan düşen kuru bir dal
        setTimeout(() => {
          if (G.mode !== 'playing' || !G.world) return;
          grantItem('branch', 1, sx + 8, sy - 6, { quiet: false });
        }, 140);
      }
    } else if (node.type === 'rock') {
      // Kazma kademesi başına +1 taş
      grantItem('stone', 1 + (usePick ? TOOL_TIER_BONUS[pick.tier] || 1 : 0), sx, sy);
    } else if (node.type === 'gold_rock') {
      // Taş kazma 1, altın kazma 2, elmas kazma 3 cevher çıkarır
      grantItem('gold_ore', pick.tier, sx, sy);
    } else if (node.type === 'diamond_rock') {
      // Altın kazma (2) 1 elmas, elmas kazma (3) 2 elmas çıkarır
      grantItem('diamond', Math.max(1, pick.tier - 1), sx, sy);
    } else if (node.type === 'bush') {
      grantItem('fruit', 1, sx, sy);
      grantItem('fiber', useKnife ? 1 : (node.hp <= 0 ? 1 : 0), sx + 6, sy - 6);
    } else if (node.type === 'fiber') {
      // Bıçak kademesi başına +1 lif; kök tamamen sökülünce +1 bonus
      grantItem('fiber', 1 + (useKnife ? TOOL_TIER_BONUS[knife.tier] || 1 : 0), sx, sy);
      if (node.hp <= 0) grantItem('fiber', 1, sx + 5, sy - 5, { quiet: true });
    } else if (node.type === 'branch') {
      grantItem('branch', randInt(G.rng, 1, 2), sx, sy);
    } else if (node.type === 'log') {
      grantItem('wood', 2, sx, sy);
      grantItem('branch', 1, sx + 8, sy - 6);
    }
    const snd = NODE_HIT_SOUND[node.type] || 'chop';
    Sound.play(snd);

    if (node.hp <= 0) {
      node.hp = 0; node.depleted = true;
      node.respawnAt = G.t + randRange(G.rng, info.respawn[0], info.respawn[1]);
      // Devrilen ağaç / kırılan kaya: çarpışma kutusu kalkar, daha çok parçacık saçılır
      if (node.collider) removeCollider(G.world, node.collider);
      spawnNodeBreakParticles(node);
      if (tree) { addShake(1.2); Sound.play('hit'); }
      else if (node.type === 'gold_rock' || node.type === 'diamond_rock') { addShake(1.8); Sound.play('mine'); }
      else if (node.type === 'rock') { addShake(1.4); Sound.play('mine'); }
      G.interactTarget = findInteractTarget();
    }
  }

  /** Kamp ateşine odun ekler; sönmüşse yeniden yakar. */
  function refuelCampfire(s) {
    if (countItem('wood') < 1) {
      Sound.play('deny');
      toast('Ateşe odun eklemek için oduna ihtiyacın var.', 'wood', 'warn', 2600);
      return;
    }
    const wasOut = s.fuel <= 0.5 || !s.lit;
    if (!wasOut && s.fuel >= fireMaxFuel(s) - 6) {
      Sound.play('deny');
      toast('Bu ateş zaten harlı yanıyor.', 'campfire', 'info', 2200);
      return;
    }
    removeItem('wood', 1);
    s.fuel = Math.min(fireMaxFuel(s), Math.max(0, s.fuel) + 75);
    s.lit = true;
    s.pulse = 0.6;
    G.swingT = 0.2; G.swingTool = 'hand';
    G.harvestCd = 0.3;
    Sound.play(wasOut ? 'light' : 'place');
    spawnEmbers(s.x, s.y - 10, 10);
    addFloater(s.x, s.y - 30, wasOut ? 'Ateş yeniden yandı!' : 'Odun eklendi · +75 sn', '#ffc46b');
    onInventoryChanged();
    G.interactTarget = findInteractTarget();
  }

  /** E tuşu: hedefe göre kaynak toplar veya ateşe odun ekler. */
  function tryInteract() {
    if (G.mode !== 'playing' || G.modal || G.submodal) return;
    if (G.harvestCd > 0) return;
    const t = findInteractTarget();
    if (!t) return;
    if (t.kind === 'fire') refuelCampfire(t.struct);
    else if (t.kind === 'node') harvestNode(t.node);
    else if (t.kind === 'cabin') sleepInCabin();
    else if (t.kind === 'fish') startFishing();
    else if (t.kind === 'fish_need_rod') {
      Sound.play('deny');
      toast('Balık tutmak için önce Olta üretmelisin (C).', 'fishing_rod', 'warn', 2400);
    }
  }

  // ---------- Balık tutma, pişirme ve kulübede uyuma ----------
  /** Oyuncunun çevresinde / baktığı yönde su var mı? */
  function nearWater() {
    if (!G.world) return false;
    const dir = DIR_VEC[G.dir] || [0, 1];
    for (const d of [12, 20, 28, 36]) {
      if (waterAtPx(G.world, G.px + dir[0] * d, G.py + dir[1] * d)) return true;
    }
    for (const [ox, oy] of [[14, 0], [-14, 0], [0, 14], [0, -14], [20, 20], [-20, 20], [20, -20], [-20, -20]]) {
      if (waterAtPx(G.world, G.px + ox, G.py + oy)) return true;
    }
    return false;
  }
  /** Su sıçraması: damlalar ve kısa bir halka efekti. */
  function spawnWaterSplash(x, y, n = 8) {
    for (let i = 0; i < n; i++) {
      addParticle({
        x: x + rnd(-4, 4), y: y - rnd(0, 2), vx: rnd(-22, 22), vy: -rnd(14, 42), gravity: 90,
        life: rnd(0.35, 0.7), size: rnd(1, 2.2), color: i % 3 ? '#bfe9ec' : '#eafcfa', alpha: 0.8, shape: 'spark'
      });
    }
    addParticle({ x, y: y - 1, vx: 0, vy: -4, life: 0.5, size: 5, grow: 14, color: '#cfeef0', alpha: 0.28, shape: 'smoke' });
  }
  /** Baktığın yönde (yoksa çevrede) balık tutulacak ilk su noktası. */
  function findFishingSpot() {
    const dir = DIR_VEC[G.dir] || [0, 1];
    for (const d of [20, 28, 36, 44, 52]) {
      const x = G.px + dir[0] * d, y = G.py + dir[1] * d;
      if (waterAtPx(G.world, x, y)) return { x, y };
    }
    for (const [ox, oy] of [[16, 0], [-16, 0], [0, 16], [0, -16], [24, 24], [-24, 24], [24, -24], [-24, -24]]) {
      if (waterAtPx(G.world, G.px + ox, G.py + oy)) return { x: G.px + ox, y: G.py + oy };
    }
    return null;
  }
  function startFishing() {
    if (G.fishing) return;
    if (!hasItem('fishing_rod')) {
      Sound.play('deny');
      toast('Balık tutmak için önce Olta üretmelisin (C).', 'fishing_rod', 'warn', 2400);
      return;
    }
    const spot = findFishingSpot();
    if (!spot) {
      Sound.play('deny');
      toast('Yakında balık tutulacak su yok.', 'raw_fish', 'warn', 2200);
      return;
    }
    // Suya bakacak şekilde yönel
    const dx = spot.x - G.px, dy = spot.y - G.py;
    G.dir = Math.abs(dx) > Math.abs(dy) ? (dx > 0 ? 'right' : 'left') : (dy > 0 ? 'down' : 'up');
    G.fishing = { t: 2.2, total: 2.2, x: spot.x, y: spot.y, sx: G.px, sy: G.py, caught: false };
    Sound.play('fish');
    spawnWaterSplash(spot.x, spot.y, 5);
    toast('Oltayı suya attın...', 'raw_fish', 'info', 1600);
  }
  /** Balık tutma animasyonu/zamanlayıcısı: şamandıra bekler, oltaya balık takılır, sonra çekilir. */
  function updateFishing(dt) {
    const fi = G.fishing;
    if (!fi) return;
    // Olta elden çıktıysa veya oyuncu uzaklaştıysa iptal
    if (!hasItem('fishing_rod') || Math.hypot(G.px - fi.sx, G.py - fi.sy) > 26) {
      G.fishing = null;
      toast('Olta geri çekildi.', 'fishing_rod', 'info', 1600);
      return;
    }
    fi.t -= dt;
    // Şamandıra çevresinde küçük halkalar
    if (Math.random() < dt * 3) {
      addParticle({
        x: fi.x + rnd(-3, 3), y: fi.y, vx: rnd(-4, 4), vy: -rnd(2, 6), life: 0.7,
        size: 1.2, color: '#cfeef0', alpha: 0.5, shape: 'spark'
      });
    }
    if (!fi.caught && fi.t <= 0.55) {
      fi.caught = true;
      spawnWaterSplash(fi.x, fi.y, 8);
      Sound.play('fish');
      toast('Oltaya bir şey takıldı!', 'raw_fish', 'info', 1200);
    }
    if (fi.t > 0) return;
    G.fishing = null;
    spawnWaterSplash(fi.x, fi.y, 12);
    grantItem('raw_fish', 1, G.px, G.py - 22);
    Sound.play('fish');
    toast('Bir balık yakaladın! Ateşin yanında pişir.', 'raw_fish', 'good', 3000);
  }
  /** Çiğ balığı yakındaki yanan ateşte kızartır (P tuşu veya meşale çubuğundan F). */
  function cookFish() {
    if (G.mode !== 'playing' || G.modal || G.submodal) return false;
    if (countItem('raw_fish') < 1) {
      Sound.play('deny');
      toast('Önce balık tutmalısın: göl kıyısında E.', 'raw_fish', 'info', 2600);
      return false;
    }
    const n = nearestLitFire(G.px, G.py);
    if (!n || n.d > 78) {
      Sound.play('deny');
      toast('Pişirmek için yanan bir ateşin yanına gel.', 'campfire', 'warn', 2600);
      return false;
    }
    removeItem('raw_fish', 1);
    addItem('cooked_fish', 1);
    Sound.play('eat');
    spawnEmbers(G.px, G.py - 8, 6);
    floatText('Balık pişti', '#e8a25e');
    toast('Balık pişti: Kızarmış Balık · Açlık +55, Can +12', 'cooked_fish', 'good', 3000);
    questEvent('cooked_fish', 1);
    onInventoryChanged();
    updateTasksUI();
    return true;
  }
  /** Altın cevherini yanan ateşte külçeye döker: 2 Altın Cevheri + 1 Odun → 1 Altın Külçe. */
  function refineGold() {
    if (G.mode !== 'playing' || G.modal || G.submodal) return false;
    if (countItem('gold_ore') < 2) {
      Sound.play('deny');
      toast('Külçe dökmek için 2 Altın Cevheri gerekli.', 'gold_ore', 'info', 2600);
      return false;
    }
    if (countItem('wood') < 1) {
      Sound.play('deny');
      toast('Külçe dökmek için ateşe 1 Odun gerekli.', 'wood', 'warn', 2600);
      return false;
    }
    const n = nearestLitFire(G.px, G.py);
    if (!n || n.d > 78) {
      Sound.play('deny');
      toast('Altın dökmek için yanan bir ateşin yanına gel.', 'campfire', 'warn', 2600);
      return false;
    }
    removeItem('gold_ore', 2);
    removeItem('wood', 1);
    addItem('gold_bar', 1);
    Sound.play('light');
    spawnEmbers(G.px, G.py - 8, 9);
    floatText('Altın Külçe döküldü', '#ffe98a');
    toast('Altın Külçe döküldü! Altın ve elmas aletler için kullanılır.', 'gold_bar', 'good', 3200);
    questEvent('gold_bar', 1);
    onInventoryChanged();
    if (G.modal === 'inventory') renderInventory();
    updateTasksUI();
    return true;
  }
  /** Kulübede dinlenme: gündüz/akşamüstü akşamı bekler, geceyse sabaha kadar uyur. */
  function sleepInCabin() {
    if (G.sleepCd > 0) return;
    G.sleepCd = 2.5;
    // Gece veya şafak: sabaha kadar uyu. Gündüz ya da alacakaranlık: akşamı hızla geç.
    const asleep = G.phase === 'night' || G.phase === 'dawn';
    if (asleep) {
      // Gece yarısını geçtiysek gün zaten onNewDay ile arttı; 18:00 sonrası uyku yeni güne geçirir
      if (G.time >= 1080) G.day += 1;
      G.time = 390;
      G.darkness = darknessAt(G.time);
      G.phase = phaseAt(G.time); G.prevPhase = G.phase;
      despawnCreaturesAtDawn();
      Sound.play('dawn');
      toast(`Kulübede uyudun · Gün ${G.day}, 06:30`, 'home', 'good', 4200);
      questEvent('dawn', 1);
      updateTasksUI();
    } else {
      // Akşamı bekle: saati doğrudan geceye (19:35) al ve evre geçişlerini tetikle.
      // Böylece gece görevleri için günün geri kalanını saatlerce beklemek gerekmez.
      const from = G.phase;
      G.time = 1175; // 19:35 — hava kararmış, Gölge Dişleri uyanmış olur
      G.darkness = darknessAt(G.time);
      G.phase = phaseAt(G.time);
      G.prevPhase = G.phase;
      if (from !== 'dusk' && from !== 'night') onPhaseChange(from, 'dusk');
      if (G.phase === 'night') onPhaseChange('dusk', 'night');
      G.hunger = Math.max(6, G.hunger - 8);
      toast('Kulübede akşamı bekledin · Gece çöktü; şimdi E ile sabaha kadar uyuyabilirsin.', 'moon', 'info', 4600);
      updateTasksUI(false);
    }
    G.energy = 100;
    G.hp = Math.min(100, G.hp + 12);
    floatText(asleep ? 'Uyudun' : 'Akşamı bekledin', '#f0d49a');
    G.interactTarget = findInteractTarget();
  }

  // ---------- Hava durumu (yağmur / sis) ----------
  /** Süresi bitince yeni hava durumunu seçer. */
  function pickNextWeather() {
    const r = Math.random();
    const type = r < 0.34 ? 'rain' : r < 0.5 ? 'fog' : 'clear';
    const t = type === 'rain' ? rnd(40, 75) : type === 'fog' ? rnd(30, 55) : rnd(65, 110);
    if (type !== G.weather.type) {
      toast(
        type === 'rain' ? 'Yağmur başlıyor... Ateşin daha hızlı tükenir.'
          : type === 'fog' ? 'Sis çöküyor... Görüş azalıyor.'
          : 'Hava açıyor.',
        type === 'rain' ? 'rain' : type === 'fog' ? 'eye' : 'sun',
        type === 'clear' ? 'good' : 'info', 3000
      );
    }
    G.weather.type = type;
    G.weather.t = t;
  }
  /** Hava durumu zamanlayıcısı, yumuşak geçiş ve yağmur sesi. */
  function updateWeather(dt) {
    const W = G.weather;
    W.t -= dt;
    if (W.t <= 0) pickNextWeather();
    const target = W.type === 'clear' ? 0 : 1;
    W.fade += clamp(target - W.fade, -dt * 0.6, dt * 0.6);
    if (W.type === 'rain' && W.fade > 0.25) {
      G.rainSoundT -= dt;
      if (G.rainSoundT <= 0) { G.rainSoundT = rnd(0.35, 0.8); Sound.play('rain'); }
    }
  }

  // ---------- Yiyecek, meşale, yapı yerleştirme ----------
  function floatText(text, color) { addFloater(G.px, G.py - 34, text, color || '#ffffff'); }

  /** Yiyecek ve şifa eşyalarını kullanır (hızlı çubuk F veya envanter düğmesi). */
  function useConsumable(id) {
    const it = ITEMS[id];
    if (!it || countItem(id) < 1) { Sound.play('deny'); return false; }
    const useful = (it.hunger && G.hunger < 99.5) || (it.heal && G.hp < 99.5) || (it.energy && G.energy < 99.5);
    if (!useful) {
      Sound.play('deny');
      toast('Buna şimdi ihtiyacın yok.', id, 'info', 2200);
      return false;
    }
    removeItem(id, 1);
    const parts = [];
    if (it.hunger) { G.hunger = Math.min(100, G.hunger + it.hunger); parts.push(`Açlık +${it.hunger}`); }
    if (it.heal) { G.hp = Math.min(100, G.hp + it.heal); parts.push(`Can +${it.heal}`); }
    if (it.energy) { G.energy = Math.min(100, G.energy + it.energy); parts.push(`Enerji +${it.energy}`); }
    Sound.play('eat');
    floatText(parts.join(' · '), '#a8e07a');
    toast(`${it.name} kullandın · ${parts.join(', ')}`, id, 'good', 2400);
    onInventoryChanged();
    return true;
  }

  /** Duman bombası: yakındaki yaratıkları ürkütür ve oyuncudan uzağa savurur. */
  function useSmokeBomb() {
    if (countItem('smoke_bomb') < 1) { Sound.play('deny'); return false; }
    removeItem('smoke_bomb', 1);
    for (let i = 0; i < 22; i++) {
      addParticle({
        x: G.px + rnd(-16, 16), y: G.py - rnd(0, 22), vx: rnd(-26, 26), vy: -rnd(3, 16),
        life: rnd(0.7, 1.5), size: rnd(3, 6), grow: 10, drag: 1.1, alpha: 0.5, shape: 'smoke',
        color: ['#9aa3a8', '#6f7a80', '#c3cacd'][i % 3]
      });
    }
    Sound.play('rustle');
    let n = 0;
    for (const c of G.creatures) {
      if (c.dead) continue;
      const d = Math.hypot(c.x - G.px, c.y - G.py);
      if (d > 170) continue;
      const dx = (c.x - G.px) / (d || 1), dy = (c.y - G.py) / (d || 1);
      c.x += dx * 60; c.y += dy * 60;
      c.scareT = 3.2;
      n++;
    }
    toast(n ? `Duman bombası ${n} Gölge Dişini ürküttü!` : 'Duman bombası kullanıldı.', 'smoke_bomb', 'good', 2400);
    onInventoryChanged();
    return true;
  }

  /** Yanan ışık eşyasının aydınlatma yarıçapı (meşale 92, yağ lambası 150). */
  function currentLightRadius() {
    if (!G.torchOn) return 0;
    const it = ITEMS[G.lightId];
    return it && it.light ? it.light : TORCH_LIGHT_RADIUS;
  }

  function setTorch(on, silent = false, id = 'torch') {
    const prevId = G.lightId;
    if (on && !hasItem(id)) {
      if (!silent) {
        Sound.play('deny');
        toast(`Önce bir ${ITEMS[id] ? ITEMS[id].name.toLowerCase() : 'ışık'} üretmelisin (C).`, id, 'warn');
      }
      return false;
    }
    if (G.torchOn === on && (!on || G.lightId === id)) return true;
    G.torchOn = on;
    G.lightId = on ? id : null;
    if (!silent) {
      const name = on ? ITEMS[id].name : (ITEMS[prevId] ? ITEMS[prevId].name : 'Işık');
      Sound.play(on ? 'light' : 'ui');
      toast(on ? `${name} yandı — karanlıkta çevreni aydınlatıyor.` : `${name} söndürüldü.`, on ? id : (prevId || 'torch'), on ? 'good' : 'info', 2400);
    }
    floatText(on ? `${ITEMS[id].name} yandı` : 'Işık söndü', on ? '#ffd166' : '#b9b9b9');
    onInventoryChanged();
    return true;
  }

  /** Yapı yerleştirme noktası uygun mu? */
  function canPlaceStructure(kind, x, y) {
    const world = G.world;
    if (x < 30 || y < 48 || x > WORLD_PX - 30 || y > WORLD_PX - 22) return 'Burada yer yok.';
    // Su ve kıyı kontrolü (taban çevresindeki birkaç nokta)
    const pts = kind === 'shelter'
      ? [[x - 20, y - 6], [x + 20, y - 6], [x, y - 6], [x - 20, y - 22], [x + 20, y - 22], [x, y - 26], [x, y + 6]]
      : [[x, y - 4], [x - 9, y - 4], [x + 9, y - 4], [x, y - 12], [x, y + 8]];
    for (const [qx, qy] of pts) if (waterAtPx(world, qx, qy)) return 'Yapı suya kurulamaz.';
    // Diğer katı nesneler
    if (kind === 'shelter') {
      if (circleHitsColliders(world, x, y - 13, 15) || circleHitsColliders(world, x - 15, y - 12, 9) || circleHitsColliders(world, x + 15, y - 12, 9)) return 'Burada başka bir engel var.';
    } else if (circleHitsColliders(world, x, y - 4, kind === 'trap' ? 8 : 12)) return 'Burada başka bir engel var.';
    // Mevcut yapılar ve oyuncu
    for (const s of G.structures) {
      const minD = kind === 'trap' ? 26 : (kind !== 'shelter' && s.id === 'campfire' ? (kind === 'bonfire' ? 52 : 36) : 46);
      if (dist(s.x, s.y, x, y) < minD) return 'Başka bir yapıya çok yakın.';
    }
    if (kind === 'shelter') {
      if (Math.abs(G.px - x) < 24 && Math.abs(G.py - y + 6) < 26) return 'Barınak için önün biraz daha açık olmalı.';
    }
    // Yolu kapatmayacak kadar açık alan
    return '';
  }

  function placeStructureFromHotbar(kind) {
    const dir = DIR_VEC[G.dir];
    let nx = G.px + dir[0] * 28, ny = G.py + dir[1] * 28;
    // Çapraz bakışta (yukarı/aşağı) hafif kaydırma yok; taban noktası yeterli
    nx = Math.round(nx); ny = Math.round(ny);
    const err = canPlaceStructure(kind, nx, ny);
    if (err) { Sound.play('deny'); toast(err, 'warning', 'warn', 2400); return false; }
    // Eşya kimliği ile yerleştirme türü farklı olabilir (ör. spike_trap -> trap)
    const placeItemId = Object.keys(ITEMS).find((k) => ITEMS[k].place === kind) || kind;
    if (countItem(placeItemId) < 1) { Sound.play('deny'); return false; }
    if (removeItem(placeItemId, 1) < 1) return false;
    const isFire = kind === 'campfire' || kind === 'bonfire';
    let st;
    if (isFire) {
      st = {
        id: 'campfire', big: kind === 'bonfire', x: nx, y: ny,
        fuel: kind === 'bonfire' ? BONFIRE_START_FUEL : CAMPFIRE_START_FUEL,
        lit: true, starter: false, pulse: 0.5, collider: null
      };
    } else if (kind === 'trap') {
      st = { id: 'trap', x: nx, y: ny, uses: 8, cd: 0, starter: false, collider: null };
    } else {
      st = { id: 'shelter', x: nx, y: ny, fuel: 0, lit: false, starter: false, collider: null };
    }
    G.structures.push(st);
    attachStructureCollider(G.world, st);
    faceToward(nx, ny);
    G.swingT = 0.22; G.swingTool = 'hand';
    spawnPlaceDust(nx, ny);
    if (isFire) {
      Sound.play('light');
      spawnEmbers(nx, ny - 10, 10);
      toast(kind === 'bonfire' ? 'Şenlik ateşi kuruldu ve yanmaya başladı!' : 'Kamp ateşi kuruldu ve yanmaya başladı!', kind === 'bonfire' ? 'bonfire' : 'campfire', 'good', 3000);
      floatText(kind === 'bonfire' ? 'Şenlik ateşi kuruldu' : 'Kamp ateşi kuruldu', '#ffc46b');
      questEvent('campfire', 1);
      updateTasksUI();
    } else if (kind === 'trap') {
      Sound.play('place');
      toast('Kazıklı tuzak kuruldu. Yaklaşan yaratıklara hasar verir.', 'spike_trap', 'good', 3000);
      floatText('Tuzak kuruldu', '#cfe0d2');
    } else {
      Sound.play('place');
      toast('Basit barınak kuruldu. Yakınında R ile dinlenebilirsin.', 'shelter', 'good', 3000);
      floatText('Barınak kuruldu', '#f0d49a');
      questEvent('shelter', 1);
      updateTasksUI();
    }
    onInventoryChanged();
    return true;
  }

  /** Hızlı çubuktaki seçili eşyayı kullanır (F tuşu / dokunmatik Kullan düğmesi). */
  function useSelectedHotbar() {
    if (G.mode !== 'playing' || G.modal || G.submodal) return;
    const entry = selectedHotbarEntry();
    if (!entry) {
      const craftKey = document.body.classList.contains('is-touch') ? 'Üret' : 'C';
      toast(`Kullanılacak eşya yok. Kaynak toplayıp ${craftKey} ile üretim yap.`, 'leaf', 'info', 2200);
      return;
    }
    const it = ITEMS[entry.id];
    if (entry.id === 'raw_fish' && nearestLitFireDist(G.px, G.py) <= 78) cookFish();
    else if (entry.id === 'gold_ore' && nearestLitFireDist(G.px, G.py) <= 78) refineGold();
    else if (entry.id === 'gold_ore') { Sound.play('deny'); toast('Altın cevherini külçeye dönüştürmek için yanan bir ateşin yanında F bas.', 'gold_ore', 'info', 2600); }
    else if (it.type === 'food' || it.type === 'med') useConsumable(entry.id);
    else if (it.type === 'bomb') useSmokeBomb();
    else if (it.light) setTorch(!(G.torchOn && G.lightId === entry.id), false, entry.id);
    else if (it.place) placeStructureFromHotbar(it.place);
    else if (it.tool === 'spear') { Sound.play('ui'); toast(`${it.name} envanterdeyken seni korur: pençe hasarını ${it.defense || 0} azaltır.`, entry.id, 'info', 2600); }
    else if (it.tool) { Sound.play('ui'); toast(`${it.name} envanterdeyken ilgili kaynaklarda otomatik kullanılır.`, entry.id, 'info', 2600); }
    else { Sound.play('ui'); toast(`${it.name} üretim tariflerinde malzeme olarak kullanılır (C).`, entry.id, 'info', 2600); }
  }

  /** Envanterdeki seçili eşyayı kullanır (envanter penceresindeki "Kullan/Ye/Yak" düğmesi). */
  function useInventorySelection() {
    const s = (G.invSel >= 0 && G.invSel < MAX_INV) ? G.inv[G.invSel] : null;
    if (!s) return;
    const it = ITEMS[s.id];
    if (s.id === 'gold_ore') refineGold();
    else if (it.type === 'food' || it.type === 'med') useConsumable(s.id);
    else if (it.type === 'bomb') useSmokeBomb();
    else if (it.light) setTorch(!(G.torchOn && G.lightId === s.id), false, s.id);
    if (G.modal === 'inventory') renderInventory();
  }

  // ---------- Yere eşya bırakma ve geri alma ----------
  function dropSelectedItem() {
    const s = (G.invSel >= 0 && G.invSel < MAX_INV) ? G.inv[G.invSel] : null;
    if (!s) return;
    const id = s.id;
    removeItem(id, 1);
    if (id === G.lightId && !hasItem(id)) { G.torchOn = false; G.lightId = null; }
    if (id === 'fishing_rod') G.fishing = null;
    const dx = DIR_VEC[G.dir][0], dy = DIR_VEC[G.dir][1];
    const gx = clamp(G.px + dx * 18 + (G.rng() - 0.5) * 6, 20, WORLD_PX - 20);
    const gy = clamp(G.py + dy * 14 + 8 + (G.rng() - 0.5) * 4, 24, WORLD_PX - 16);
    if (!waterAtPx(G.world, gx, gy)) {
      G.groundItems.push({ id, x: gx, y: gy, t: 0, delay: 1.1 });
      floatText(`${ITEMS[id].name} bırakıldı`, '#e8e2c8');
    } else {
      floatText(`${ITEMS[id].name} kayboldu`, '#b9b9b9');
    }
    Sound.play('place');
    onInventoryChanged();
    if (G.modal === 'inventory') renderInventory();
  }
  function updateGroundItems(dt) {
    if (!G.groundItems || !G.groundItems.length) return;
    for (let i = G.groundItems.length - 1; i >= 0; i--) {
      const g = G.groundItems[i];
      g.t += dt;
      if (g.t < g.delay) continue;
      if (dist(g.x, g.y, G.px, G.py) > 21) continue;
      const left = addItem(g.id, 1);
      if (left === 0) {
        G.groundItems.splice(i, 1);
        Sound.play('pickup');
        floatText(`${ITEMS[g.id].name} +1`, ITEM_FLOAT_COLORS[g.id] || '#ffffff');
        onInventoryChanged();
      }
    }
  }
  /** Işınlanma / yeni oyun sonrası eski zemin eşyalarını temizler. */
  function clearGroundItems() { if (G.groundItems) G.groundItems.length = 0; }

  // ---------- Üretim ----------
  function craftRecipe(id) {
    if (G.mode !== 'playing') return false;
    const r = RECIPES.find((x) => x.id === id);
    if (!r) return false;
    if (!isRecipeUnlocked(r)) {
      const q = questById(r.quest);
      Sound.play('deny');
      toast(`Bu tarif kilitli. Önce "${q ? q.title : 'görev'}" görevini tamamla.`, 'lock', 'warn', 3000);
      return false;
    }
    if (r.unique && hasItem(r.id)) { Sound.play('deny'); toast(`Zaten bir ${r.name} var.`, r.id, 'info', 2200); return false; }
    for (const [mid, n] of r.needs) {
      if (countItem(mid) < n) {
        Sound.play('deny');
        toast(`${ITEMS[mid].name} yetersiz — ${n} adet gerekiyor.`, mid, 'warn', 2600);
        return false;
      }
    }
    // Malzemeleri düş, eşyayı ekle; sığmazsa malzemeleri geri ver
    const backup = G.inv.map((s) => (s ? { ...s } : null));
    for (const [mid, n] of r.needs) removeItem(mid, n);
    const left = addItem(r.id, 1);
    if (left > 0) {
      G.inv = backup;
      Sound.play('deny');
      toast('Çantada yer yok! Önce bir yuva boşalt.', 'warning', 'warn', 2600);
      if (G.modal === 'craft') renderCraft();
      return false;
    }
    G.stats.crafted += 1;
    if (r.id === 'stone_axe') questEvent('axe', 1);
    // Altın ve elmas alet üretimi ilgili görev sayaçlarını ilerletir
    if (GOLD_TOOL_IDS.includes(r.id)) questEvent('gold_tools', 1);
    if (DIAMOND_TOOL_IDS.includes(r.id)) questEvent('diamond_tools', 1);
    Sound.play('craft');
    toast(`${r.name} üretildi!`, r.id, 'good', 2800);
    floatText(`${r.name} üretildi`, '#ffe9a8');
    spawnCraftSparkles(G.px, G.py - 20);
    onInventoryChanged();
    if (G.modal === 'craft') renderCraft();
    updateTasksUI();
    return true;
  }

  // ---------- Hasar, ölüm ----------
  function damagePlayer(amount, srcX, srcY, cause = 'beast') {
    if (G.mode !== 'playing' || G.invuln > 0) return false;
    // Yönetici paneli: ölümsüzlük modunda hasar alınmaz
    if (G.godMode) { G.hp = 100; return false; }
    // En iyi mızrak envanterdeyken Gölge Dişlerinin pençe hasarını azaltır (tahta 2, taş 4, elmas 8)
    if (cause === 'beast') {
      const sp = bestSpear();
      if (sp) amount = Math.max(1, amount - (sp.defense || 0));
    }
    G.hp = Math.max(0, G.hp - amount);
    G.invuln = 0.9;
    G.hurtT = 0.55;
    G.lastHurtT = G.t;
    addShake(6);
    Sound.play('hurt');
    UI['damage-flash'].classList.remove('hit');
    // Yeniden tetiklemek için reflow
    void UI['damage-flash'].offsetWidth;
    UI['damage-flash'].classList.add('hit');
    floatText(`-${Math.round(amount)} can`, '#ff6b6b');
    spawnHitSparks(G.px, G.py - 14, '#ff6b6b');
    // Hafif geri savrulma (su / engel kontrolü ile)
    if (srcX !== undefined) {
      const dx = G.px - srcX, dy = G.py - srcY, len = Math.hypot(dx, dy) || 1;
      for (let k = 0; k < 2; k++) tryMovePlayer((dx / len) * 5, (dy / len) * 5);
    }
    if (G.hp <= 0) killPlayer(cause === 'starve' ? 'starve' : 'beast');
    return true;
  }

  function killPlayer(cause) {
    if (G.mode !== 'playing') return;
    G.hp = 0;
    G.mode = 'dead'; G.deathCause = cause; G.modal = null; G.submodal = null;
    G.gameoverShown = false; G.gameoverTimer = null;
    G.moving = false; G.running = false; G.resting = false;
    G.interactHeld = false; G.restHeld = false; G.touchRest = false; G.touchRun = false;
    Keys.up = Keys.down = Keys.left = Keys.right = false; Keys.sprint = false; Keys.rest = false;
    for (const k of Object.keys(Touch)) { if (k !== 'joyX' && k !== 'joyY') Touch[k] = null; }
    Touch.joyX = 0; Touch.joyY = 0;
    G.interactTarget = null;
    clearSave();
    Sound.play('death');
    Sound.play('hit');
    addShake(10);
    spawnDeathBurst(G.px, G.py - 12);
    syncScreens();
    updateTouchVisual();
    G.gameoverTimer = setTimeout(() => {
      G.gameoverTimer = null;
      if (G.mode === 'dead') showGameOverScreen();
    }, 1400);
  }

  // ======================================================================
  // 8) PARÇACIKLAR, ORTAM EFEKTİ VE GECE YARATIKLARI
  // ======================================================================
  const TAU = Math.PI * 2;
  const rnd = (a = 1, b) => (b === undefined ? Math.random() * a : a + Math.random() * (b - a));

  function addParticle(p) {
    const ps = G.particles;
    if (ps.length > 560) ps.splice(0, 50);
    const life = p.life || 0.6;
    ps.push({
      x: 0, y: 0, vx: 0, vy: 0, gravity: 0, drag: 0, grow: 0, size: 2, color: '#ffffff',
      alpha: 1, glow: false, shape: 'rect', fadeIn: 0, wander: false, seed: Math.random() * TAU,
      life, maxLife: life, ...p
    });
  }
  function addFloater(x, y, text, color) {
    if (G.floaters.length > 26) G.floaters.shift();
    // Aynı anda aynı noktada beliren yazılar üst üste binmesin diye yenisi yukarı kaydırılır
    for (const f of G.floaters) {
      if (Math.abs(f.x - x) < 26 && f.life > f.maxLife - 0.5) y = Math.min(y, f.y - 10);
    }
    G.floaters.push({ x, y, text, color: color || '#ffffff', life: 1.3, maxLife: 1.3, vy: -26 });
  }

  // ---------- Küçük efekt üreticileri ----------
  function spawnHarvestChips(x, y, colors) {
    for (let i = 0; i < 8; i++) {
      const a = -Math.PI * rnd(0.12, 0.88), v = rnd(26, 80);
      addParticle({
        x: x + rnd(-6, 6), y: y + rnd(-6, 6), vx: Math.cos(a) * v, vy: Math.sin(a) * v - 10,
        gravity: 230, life: rnd(0.4, 0.72), size: rnd() < 0.4 ? 1.5 : 2.2,
        color: colors[Math.floor(Math.random() * colors.length)], shape: 'rect'
      });
    }
    // Kısa süreli beyaz vuruş kıvılcımı
    addParticle({ x, y, vx: 0, vy: 0, life: 0.14, size: 10, grow: 34, color: '#fff6d8', alpha: 0.75, glow: true, shape: 'ring' });
  }
  function spawnNodeBreakParticles(node) {
    const colors = NODE_CHIP_COLORS[node.type] || ['#c9b384'];
    const tree = isTreeType(node.type);
    const n = tree ? 22 : 16;
    for (let i = 0; i < n; i++) {
      const a = -Math.PI * rnd(0.05, 0.95), v = rnd(30, 120);
      addParticle({
        x: node.x + rnd(-9, 9), y: node.y - (tree ? rnd(8, 34) : rnd(2, 12)), vx: Math.cos(a) * v, vy: Math.sin(a) * v - 22,
        gravity: tree ? 120 : 250, drag: tree ? 1.3 : 0.3, life: rnd(0.55, tree ? 1.25 : 0.85),
        size: rnd(1.5, 2.8), color: colors[Math.floor(Math.random() * colors.length)],
        shape: tree ? 'leaf' : 'rect', wander: tree
      });
    }
    if (tree) {
      // Yaprak halkası: birkaç yaprak yavaşça süzülür
      for (let i = 0; i < 10; i++) {
        addParticle({
          x: node.x + rnd(-16, 16), y: node.y - rnd(18, 40), vx: rnd(-16, 16), vy: rnd(4, 18), gravity: 8, drag: 1.1,
          life: rnd(1.1, 1.9), size: rnd(2, 3), color: ['#5f9f4e', '#8ac867', '#b6d673'][Math.floor(Math.random() * 3)],
          shape: 'leaf', wander: true, alpha: 0.95
        });
      }
    }
  }
  function spawnNodeRespawnParticles(node) {
    const tree = isTreeType(node.type);
    for (let i = 0; i < 9; i++) {
      addParticle({
        x: node.x + rnd(-10, 10), y: node.y - rnd(0, 8), vx: rnd(-8, 8), vy: -rnd(14, 34), drag: 0.8,
        life: rnd(0.55, 0.95), size: rnd(1.4, 2.4), color: tree ? '#b7f08a' : (node.type === 'rock' ? '#cfe6f2' : '#e5f7a8'),
        glow: true, shape: 'spark', alpha: 0.9
      });
    }
  }
  function spawnEmbers(x, y, n = 8) {
    for (let i = 0; i < n; i++) {
      addParticle({
        x: x + rnd(-6, 6), y: y + rnd(-3, 4), vx: rnd(-14, 14), vy: -rnd(18, 48), gravity: -16, drag: 0.5,
        life: rnd(0.5, 1.05), size: rnd(1, 2), color: Math.random() < 0.5 ? '#ffb347' : '#ffd978', glow: true, shape: 'spark'
      });
    }
  }
  function spawnPlaceDust(x, y) {
    for (let i = 0; i < 16; i++) {
      const a = rnd(TAU), sp = rnd(14, 44);
      addParticle({
        x: x + Math.cos(a) * rnd(2, 12), y: y + Math.sin(a) * rnd(1, 5) - 2, vx: Math.cos(a) * sp, vy: -rnd(4, 22) + Math.sin(a) * sp * 0.3,
        gravity: 70, drag: 1.4, grow: 4, life: rnd(0.4, 0.75), size: rnd(1.6, 2.8),
        color: ['#d6c299', '#b79f78', '#8f7b5c'][Math.floor(Math.random() * 3)], alpha: 0.8
      });
    }
  }
  function spawnCraftSparkles(x, y) {
    for (let i = 0; i < 14; i++) {
      const a = rnd(TAU), r = rnd(6, 20);
      addParticle({
        x: x + Math.cos(a) * r, y: y + Math.sin(a) * r * 0.6, vx: Math.cos(a) * 12, vy: -rnd(12, 34),
        drag: 0.8, life: rnd(0.45, 0.8), size: rnd(1.2, 2.2), color: i % 2 ? '#ffe08a' : '#b8f08a', glow: true, shape: 'spark'
      });
    }
  }
  function spawnHitSparks(x, y, color) {
    for (let i = 0; i < 9; i++) {
      const a = rnd(TAU), sp = rnd(30, 90);
      addParticle({
        x, y, vx: Math.cos(a) * sp, vy: Math.sin(a) * sp - 12, gravity: 160, drag: 1.2, life: rnd(0.25, 0.5),
        size: rnd(1.5, 2.4), color, shape: 'spark', glow: true
      });
    }
  }
  function spawnDeathBurst(x, y) {
    for (let i = 0; i < 28; i++) {
      const a = rnd(TAU), sp = rnd(18, 84);
      addParticle({
        x, y, vx: Math.cos(a) * sp, vy: Math.sin(a) * sp - 24, gravity: 90, drag: 1.6, grow: 3, life: rnd(0.6, 1.3),
        size: rnd(1.8, 3.2), color: i % 3 === 0 ? '#ff6b6b' : (i % 3 === 1 ? '#f2e2c4' : '#9fd36a'), alpha: 0.95, shape: i % 2 ? 'leaf' : 'rect'
      });
    }
  }
  function spawnDarkMist(x, y, n = 12) {
    for (let i = 0; i < n; i++) {
      addParticle({
        x: x + rnd(-10, 10), y: y + rnd(-12, 8), vx: rnd(-16, 16), vy: -rnd(8, 28), drag: 1.2, grow: 10,
        life: rnd(0.6, 1.25), size: rnd(2.4, 4.4), color: ['#100d18', '#211d33', '#3a3154', '#594c80'][Math.floor(Math.random() * 4)],
        alpha: 0.72
      });
    }
  }

  // ---------- Ortam: kamp ateşi kıvılcımları/dumanı, ateş böcekleri, yapraklar ----------
  function emitFireParticles(dt) {
    for (const s of G.structures) {
      if (s.id !== 'campfire' || !s.lit || s.fuel <= 0) continue;
      // Yalnızca görüş alanına yakın ateşler parçacık üretir
      if (Math.abs(s.x - G.px) > View.w * 0.8 + 40 || Math.abs(s.y - G.py) > View.h * 0.8 + 60) continue;
      s.emitT = (s.emitT === undefined ? Math.random() * 0.1 : s.emitT) - dt;
      if (s.emitT <= 0) {
        s.emitT = rnd(0.08, 0.2);
        addParticle({
          x: s.x + rnd(-5, 5), y: s.y - 26 + rnd(-8, 2), vx: rnd(-9, 9), vy: -rnd(16, 40), gravity: -12, drag: 0.4,
          life: rnd(0.5, 1.1), size: rnd(1, 2), color: Math.random() < 0.5 ? '#ffb347' : '#ffe08a', glow: true, shape: 'spark', wander: Math.random() < 0.5
        });
      }
      s.smokeT = (s.smokeT === undefined ? Math.random() * 0.4 : s.smokeT) - dt;
      if (s.smokeT <= 0) {
        s.smokeT = rnd(0.38, 0.75);
        addParticle({
          x: s.x + rnd(-3, 3), y: s.y - 42, vx: rnd(3, 9), vy: -rnd(12, 20), drag: 0.2, grow: 7,
          life: rnd(1.5, 2.4), size: rnd(2.6, 4), color: '#b9b2c2', alpha: 0.2, fadeIn: 0.35, shape: 'smoke'
        });
      }
    }
  }
  function updateAmbient(dt) {
    emitFireParticles(dt);
    G.ambientT -= dt;
    if (G.ambientT > 0) return;
    G.ambientT = 0.16;
    // Gece: ateş böcekleri (ışık katmanının üstünde parlar)
    if (G.darkness > 0.34 && (Math.random() < 0.62)) {
      const fx = G.renderCamX + rnd(View.w + 60) - 30, fy = G.renderCamY + rnd(View.h + 50) - 25;
      if (!waterAtPx(G.world, fx, fy) && fx > 16 && fy > 16 && fx < WORLD_PX - 16 && fy < WORLD_PX - 16) {
        addParticle({
          x: fx, y: fy, vx: rnd(-5, 5), vy: rnd(-4, 4), drag: 0.6, wander: true, life: rnd(3.5, 7.5),
          fadeIn: 0.7, size: rnd(1.1, 1.9), color: Math.random() < 0.72 ? '#d9ff7a' : '#a8f2ff', glow: true, shape: 'spark', alpha: 0.95
        });
      }
    }
    // Gündüz / alacakaranlık: ağaçlardan süzülen yapraklar
    if (G.darkness < 0.55 && Math.random() < 0.42) {
      const lx = G.px + rnd(-View.w * 0.62, View.w * 0.62), ly = G.py + rnd(-View.h * 0.6, View.h * 0.55);
      if (lx > 16 && ly > 16 && lx < WORLD_PX - 16 && ly < WORLD_PX - 16 && !waterAtPx(G.world, lx, ly)) {
        addParticle({
          x: lx, y: ly, vx: rnd(4, 20), vy: rnd(8, 22), drag: 0.15, life: rnd(2.2, 4.2),
          size: rnd(1.7, 2.6), color: ['#5f9f4e', '#8ac867', '#c9b24a', '#d99a4a', '#6fb356'][Math.floor(Math.random() * 5)],
          shape: 'leaf', wander: true, alpha: 0.9, fadeIn: 0.2
        });
      }
    }
  }
  function updateParticles(dt) {
    const ps = G.particles;
    for (let i = ps.length - 1; i >= 0; i--) {
      const p = ps[i];
      p.life -= dt;
      if (p.life <= 0) { ps.splice(i, 1); continue; }
      if (p.wander) {
        p.vx += Math.sin(G.t * 2.3 + p.seed) * 18 * dt;
        p.vy += Math.cos(G.t * 1.9 + p.seed * 1.7) * 15 * dt;
      }
      if (p.gravity) p.vy += p.gravity * dt;
      if (p.drag) { const dr = Math.max(0, 1 - p.drag * dt); p.vx *= dr; p.vy *= dr; }
      p.x += p.vx * dt; p.y += p.vy * dt;
      if (p.grow) p.size += p.grow * dt;
    }
    const fs = G.floaters;
    for (let i = fs.length - 1; i >= 0; i--) {
      const f = fs[i];
      f.life -= dt; f.y += f.vy * dt; f.vy *= Math.max(0, 1 - 1.7 * dt);
      if (f.life <= 0) fs.splice(i, 1);
    }
  }

  // ---------- Gölge Dişleri (gece yaratıkları) ----------
  /** Nokta yanan bir kamp ateşinin güvenli çemberinde mi? */
  function isPointFireProtected(x, y, pad = 12) {
    for (const s of G.structures) {
      if (s.id !== 'campfire' || !s.lit || s.fuel <= 0) continue;
      if (dist(s.x, s.y, x, y) <= fireSafeRadius(s) + pad) return true;
    }
    return false;
  }
  /** Yaratıklar için su ve dünya sınırı çarpışması (ağaçlar / kayalar onları engellemez). */
  function creatureBlocked(x, y) {
    const w = G.world;
    if (x < 26 || y < 32 || x > WORLD_PX - 26 || y > WORLD_PX - 20) return true;
    return waterAtPx(w, x, y - 2) || waterAtPx(w, x - 5, y - 2) || waterAtPx(w, x + 5, y - 2) || waterAtPx(w, x, y - 8) || waterAtPx(w, x, y + 5);
  }

  function trySpawnCreature() {
    const world = G.world;
    const minD = Math.max(View.w, View.h) * 0.62 + 24;
    const maxD = minD + 150;
    for (let attempt = 0; attempt < 22; attempt++) {
      const a = rnd(TAU), d = rnd(minD, maxD);
      const x = G.px + Math.cos(a) * d, y = G.py + Math.sin(a) * d;
      if (x < 48 || y < 48 || x > WORLD_PX - 48 || y > WORLD_PX - 48) continue;
      if (creatureBlocked(x, y)) continue;
      if (circleHitsColliders(world, x, y - 2, 7)) continue;
      if (isPointFireProtected(x, y, 28)) continue;
      if (dist(x, y, G.px, G.py) < 165) continue;
      let tooClose = false;
      for (const c of G.creatures) if (dist(c.x, c.y, x, y) < 48) { tooClose = true; break; }
      if (tooClose) continue;
      const brute = G.day >= 2 && Math.random() < Math.min(0.34, 0.1 + (G.day - 1) * 0.055);
      const type = brute ? 'brute' : 'stalker';
      const c = {
        type, x, y, seed: rnd(100), hp: brute ? 48 : 26, maxHp: brute ? 48 : 26,
        speed: brute ? Math.min(94, 74 + G.day * 1.1) : Math.min(110, 92 + G.day * 1.4),
        dmg: brute ? 16 : 10, attackCd: 0.8, animT: rnd(2), frame: 0,
        flip: Math.cos(a) < 0 ? 1 : -1, lungeT: 0, growlT: rnd(2.2, 5.5),
        alpha: 1, fade: 1, dead: false, hitT: 0, scareT: 0, vx: 0, vy: 0, state: 'chase',
        prowlDir: Math.random() < 0.5 ? -1 : 1, sway: rnd(TAU), moving: true
      };
      G.creatures.push(c);
      spawnDarkMist(x, y - 10, 18);
      return c;
    }
    return null;
  }
  function updateNightSpawns(dt) {
    const cap = Math.min(6, 1 + Math.ceil(G.day * 0.95));
    if (G.creatures.length >= cap) return;
    G.creatureSpawnT -= dt;
    if (G.creatureSpawnT > 0) return;
    const c = trySpawnCreature();
    G.creatureSpawnT = c ? rnd(3.6, 7.2) : 1.3;
    if (c) {
      if (!G.spawnToastShown) {
        G.spawnToastShown = true;
        toast('Karanlıkta gözler parlıyor... Gölge Dişleri yaklaşıyor!', 'eye', 'danger', 3800);
      }
      if (Math.random() < 0.5) Sound.play('howl');
    }
  }
  /** Şafak sökerken tüm yaratıklar karanlığa karışır. */
  function despawnCreaturesAtDawn() {
    let n = 0;
    for (const c of G.creatures) {
      if (c.dead) continue;
      c.dead = true; c.fade = 1;
      spawnDarkMist(c.x, c.y - 10, 22);
      n++;
    }
    if (n > 0) Sound.play('rustle');
  }
  /** Ölüm sonrası / menüye dönüşte yaratık ve efektleri temizler. */
  function clearCombatEffects() {
    G.creatures.length = 0;
    G.particles.length = 0;
    G.floaters.length = 0;
  }

  // ---------- Savaş: mızrak savurma ve yaratık hasarı ----------
  /** En iyi mızrağı döndürür (elmas > taş > tahta). */
  function bestSpear() {
    for (const id of ['diamond_spear', 'spear', 'wooden_spear']) if (hasItem(id)) return ITEMS[id];
    return null;
  }
  /** Yaratığa hasar uygular; can biterse karanlığa karıştırır. */
  function damageCreature(c, dmg, fromX, fromY, byPlayer) {
    if (!c || c.dead) return false;
    c.hp -= dmg;
    c.hitT = 0.22;
    const dx = c.x - fromX, dy = c.y - fromY, d = Math.hypot(dx, dy) || 1;
    c.x += (dx / d) * 10; c.y += (dy / d) * 10;
    addFloater(c.x, c.y - 24, `-${Math.round(dmg)}`, '#ff8a7a');
    spawnHitSparks(c.x, c.y - 10, '#ff8a7a');
    Sound.play('hit');
    if (byPlayer) { questEvent('repel', 1); updateTasksUI(); }
    if (c.hp <= 0) {
      c.dead = true; c.fade = 1;
      addShake(2);
      spawnDarkMist(c.x, c.y - 8, 10);
      Sound.play('growl');
    }
    return true;
  }
  /** Boşluk / sol tık: önündeki yaratıklara mızrakla vurur. */
  function performAttack() {
    if (G.mode !== 'playing' || G.modal || G.submodal || G.attackCd > 0) return false;
    const w = bestSpear();
    const dmg = w ? (w.attack || 6) : 2;
    G.attackCd = 0.55; G.attackT = 0.2;
    // Mızrak kademesi savurma görselinin rengini belirler (elmas mızrak parlak camgöbeği)
    G.swingT = 0.2; G.swingTool = 'spear'; G.swingTier = w ? (w.tier || 1) : 0;
    Sound.play('swing');
    const reach = 42;
    const dir = DIR_VEC[G.dir] || [0, 1];
    for (const c of G.creatures) {
      if (c.dead) continue;
      const dx = c.x - G.px, dy = c.y - G.py, d = Math.hypot(dx, dy) || 1;
      if (d > reach) continue;
      // Önündeki geniş yay; çok yakındaysa yön aranmaz
      if (d > 18 && (dx * dir[0] + dy * dir[1]) / d < 0.05) continue;
      damageCreature(c, dmg, G.px, G.py, true);
    }
    return true;
  }

  function updateCreatures(dt) {
    const list = G.creatures;
    if (!list.length) return;
    // Gündüz olduysa (herhangi bir nedenle kaçırılmış evre geçişi) yaratıklar dağılır
    if (G.phase === 'day') {
      for (const c of list) if (!c.dead) { c.dead = true; c.fade = 1; spawnDarkMist(c.x, c.y - 10, 14); }
    }
    const protectedNow = isPlayerProtected();
    for (let i = list.length - 1; i >= 0; i--) {
      const c = list[i];
      c.attackCd = Math.max(0, c.attackCd - dt);
      c.lungeT = Math.max(0, c.lungeT - dt);
      c.hitT = Math.max(0, c.hitT - dt);
      c.growlT -= dt;
      if (c.dead) {
        c.fade -= dt * 2.3; c.alpha = Math.max(0, c.fade);
        if (Math.random() < dt * 16) spawnDarkMist(c.x + rnd(-9, 9), c.y - rnd(2, 20), 1);
        if (c.fade <= 0) list.splice(i, 1);
        continue;
      }
      // Duman bombasından ürküp kaçış
      if (c.scareT > 0) {
        c.scareT -= dt;
        const dx = c.x - G.px, dy = c.y - G.py, d = Math.hypot(dx, dy) || 1;
        const spd = c.speed * 1.2;
        const nx = c.x + (dx / d) * spd * dt, ny = c.y + (dy / d) * spd * dt;
        if (!creatureBlocked(nx, c.y)) c.x = clamp(nx, 26, WORLD_PX - 26);
        if (!creatureBlocked(c.x, ny)) c.y = clamp(ny, 32, WORLD_PX - 20);
        c.flip = dx < 0 ? -1 : 1;
        c.moving = true;
        c.animT += dt * 12; c.frame = Math.floor(c.animT) % 4; c.sway += dt * 2.6;
        c.state = 'flee';
        continue;
      }
      // En yakın yanan ateş
      let fire = null, fd = Infinity;
      for (const s of G.structures) {
        if (s.id !== 'campfire' || !s.lit || s.fuel <= 0) continue;
        const d = dist(c.x, c.y, s.x, s.y);
        if (d < fd) { fd = d; fire = s; }
      }
      let tx, ty, spd;
      // Koruma merkezi: oyuncunun içindeki ateş çemberi ya da taşınan ışığın çevresi
      let guard = null;
      if (protectedNow) {
        if (fire && fd <= fireSafeRadius(fire) + 6) guard = { x: fire.x, y: fire.y, r: fireSafeRadius(fire) };
        else if (G.torchOn) guard = { x: G.px, y: G.py, r: Math.max(18, currentLightRadius() * 0.4) };
      }
      const onRing = !!guard && Math.hypot(c.x - guard.x, c.y - guard.y) < guard.r + 70;
      if (onRing) {
        // Oyuncu güvenli çemberde: yaratık halkanın hemen dışında daire çizip pusuda bekler
        const ang = Math.atan2(c.y - guard.y, c.x - guard.x) + c.prowlDir * 0.46;
        const R = guard.r + 28 + (c.type === 'brute' ? 6 : 0);
        tx = guard.x + Math.cos(ang) * R; ty = guard.y + Math.sin(ang) * R;
        spd = c.speed * 0.44;
        if (Math.random() < dt * 0.5) c.prowlDir *= -1;
        c.state = 'prowl';
      } else {
        tx = G.px; ty = G.py;
        spd = c.speed;
        if (c.type === 'stalker') {
          if (dist(G.px, G.py, c.x, c.y) > 190) spd *= 0.74;        // uzaktan sinsi takip
          else if (dist(G.px, G.py, c.x, c.y) > 90) spd *= 0.9;
          else spd *= 1.06;                                          // yakında atılım
        }
        c.state = 'chase';
      }
      // Yumuşak yönelme
      let dx = tx - c.x, dy = ty - c.y; const len = Math.hypot(dx, dy);
      let slow = 1;
      if (c.state === 'prowl' && len < 7) slow = 0.12;
      if (c.lungeT > 0) slow = 0.35;
      const wantVx = len > 0.01 ? (dx / len) * spd * slow : 0, wantVy = len > 0.01 ? (dy / len) * spd * slow : 0;
      const acc = Math.min(1, dt * 5);
      c.vx = lerp(c.vx, wantVx, acc); c.vy = lerp(c.vy, wantVy, acc);
      let mx = c.vx * dt, my = c.vy * dt;
      // Birbirlerinin içine girmesinler
      for (let j = 0; j < list.length; j++) {
        const o = list[j];
        if (o === c || o.dead) continue;
        const ox = c.x - o.x, oy = c.y - o.y, od = Math.hypot(ox, oy);
        if (od > 0.01 && od < 22) { const push = (22 - od) * 0.5; mx += (ox / od) * push; my += (oy / od) * push; }
      }
      // Suya giremezler; eksen ayrımlı kayma
      if (mx !== 0 && !creatureBlocked(c.x + mx, c.y)) c.x += mx;
      else if (mx !== 0) c.vx *= 0.4;
      if (my !== 0 && !creatureBlocked(c.x, c.y + my)) c.y += my;
      else if (my !== 0) c.vy *= 0.4;
      c.x = clamp(c.x, 26, WORLD_PX - 26); c.y = clamp(c.y, 32, WORLD_PX - 20);
      // Güvenli ateş çemberine asla giremezler
      for (const s of G.structures) {
        if (s.id !== 'campfire' || !s.lit || s.fuel <= 0) continue;
        const ddx = c.x - s.x, ddy = c.y - s.y, d = Math.hypot(ddx, ddy) || 0.01;
        const minR = fireSafeRadius(s) + 14;
        if (d < minR) {
          const push = minR - d;
          c.x += (ddx / d) * push; c.y += (ddy / d) * push;
          // Halkanın etrafında dolanma yönünü belirle
          c.prowlDir = (ddx * c.vy - ddy * c.vx) > 0 ? 1 : -1;
        }
      }
      // Taşınan ışığın güvenli alanına da giremezler
      if (G.torchOn) {
        const minR = Math.max(18, currentLightRadius() * 0.4) + 10;
        const ddx = c.x - G.px, ddy = c.y - G.py, d = Math.hypot(ddx, ddy) || 0.01;
        if (d < minR) {
          const push = minR - d;
          c.x += (ddx / d) * push; c.y += (ddy / d) * push;
          c.prowlDir = (ddx * c.vy - ddy * c.vx) > 0 ? 1 : -1;
        }
      }
      // Yön ve animasyon
      const sp = Math.hypot(c.vx, c.vy);
      c.moving = sp > 6;
      if (Math.abs(c.vx) > 3) c.flip = c.vx < 0 ? -1 : 1;
      if (c.moving) c.animT += dt * (c.type === 'brute' ? 7.4 : 10.4) * clamp(sp / (c.speed * 0.8), 0.5, 1.2);
      c.frame = Math.floor(c.animT) % 4;
      c.sway += dt * 2.6;
      // Hareket ederken arkasında ince bir karanlık duman izi bırakır
      if (c.moving && Math.random() < dt * 9) spawnDarkMist(c.x + rnd(-6, 6), c.y - rnd(0, 5), 1);
      // Saldırı
      const nd = dist(c.x, c.y, G.px, G.py);
      const reach = c.type === 'brute' ? 22 : 17.5;
      if (!protectedNow && nd < reach && c.attackCd <= 0) {
        if (damagePlayer(c.dmg, c.x, c.y, 'beast')) {
          c.attackCd = 1.1; c.lungeT = 0.3;
          if (Math.random() < 0.65) Sound.play('growl');
          if (G.mode !== 'playing') return;
        } else {
          c.attackCd = 0.32;
        }
      }
      // Ara sıra hırlama (oyuncu yakınken)
      if (c.growlT <= 0) {
        c.growlT = rnd(3.2, 7.5);
        if (nd < 200 && !protectedNow) Sound.play('growl');
      }
    }
  }

  // ======================================================================
  // 9) ÇİZİM — Kamera, dünya, ışık, gece, parçacıklar
  // ======================================================================
  const clampNum = (v, a = 0, b = 1) => (v < a ? a : v > b ? b : v);
  const groundIconCache = new Map();
  function groundIcon(id) {
    let c = groundIconCache.get(id);
    if (!c) { c = getIcon(id); groundIconCache.set(id, c); }
    return c;
  }

  /** Kamerayı oyuncuya yumuşakça takip ettirir; sarsıntıyı uygular. */
  function updateCamera(dt) {
    const targetX = G.px - View.w / 2, targetY = G.py - 10 - View.h / 2;
    const maxX = Math.max(0, WORLD_PX - View.w), maxY = Math.max(0, WORLD_PX - View.h);
    const tx = clamp(targetX, 0, maxX), ty = clamp(targetY, 0, maxY);
    if (!G.cam.init || Math.abs(tx - G.cam.x) > 500 || Math.abs(ty - G.cam.y) > 500) {
      G.cam.x = tx; G.cam.y = ty; G.cam.init = true;
    } else {
      const k = 1 - Math.pow(0.0012, dt);
      G.cam.x += (tx - G.cam.x) * k;
      G.cam.y += (ty - G.cam.y) * k;
    }
    let sx = 0, sy = 0;
    if (G.shake > 0.05) {
      sx = (Math.random() * 2 - 1) * G.shake;
      sy = (Math.random() * 2 - 1) * G.shake;
    }
    G.renderCamX = G.cam.x + sx;
    G.renderCamY = G.cam.y + sy;
  }

  /** Ana menü arka planı: Bekçi Açıklığı'nda süzülen kamera, yanan ocak, sıcak akşamüstü. */
  function updateMenuPreview(dt) {
    G.t += dt;
    G.previewT += dt;
    const maxX = Math.max(0, WORLD_PX - View.w), maxY = Math.max(0, WORLD_PX - View.h);
    const cx = 1246 + View.w * 0.11 + Math.sin(G.previewT * 0.13) * 30 + Math.sin(G.previewT * 0.31) * 8;
    const cy = 1128 + Math.cos(G.previewT * 0.1) * 16;
    G.cam.x = clamp(cx - View.w / 2, 0, maxX);
    G.cam.y = clamp(cy - View.h / 2, 0, maxY);
    G.cam.init = true;
    G.renderCamX = G.cam.x; G.renderCamY = G.cam.y;
    emitFireParticles(dt);
    // Önizlemede ara sıra yükselen kıvılcımlar
    G.previewEmberT = (G.previewEmberT === undefined ? 0.6 : G.previewEmberT) - dt;
    if (G.previewEmberT <= 0) { G.previewEmberT = rnd(0.5, 1.1); spawnEmbers(STARTER_FIRE_POS.x, STARTER_FIRE_POS.y - 12, 3); }
    updateParticles(dt);
    // Oyuncu menüde hafifçe nefes alır gibi dursun
    G.frame = 0;
    G.moving = false; G.running = false; G.resting = false; G.torchOn = false; G.lightId = null;
  }

  // ---------- Parçacık çizimi ----------
  function particleAlpha(p) {
    let a = p.alpha;
    const lf = p.life / p.maxLife;
    if (p.fadeIn) a *= clampNum((p.maxLife - p.life) / p.fadeIn, 0, 1);
    if (p.shape === 'smoke') a *= clampNum(lf / 0.55, 0, 1);
    else a *= clampNum(p.life / (p.maxLife * 0.38), 0, 1);
    return clampNum(a, 0, 1);
  }
  function renderParticles(g, camX, camY, glowPass) {
    const ps = G.particles;
    for (let i = 0; i < ps.length; i++) {
      const p = ps[i];
      if (!!p.glow !== glowPass) continue;
      const x = p.x - camX, y = p.y - camY;
      const m = 24;
      if (x < -m || y < -m || x > View.w + m || y > View.h + m) continue;
      const a = particleAlpha(p);
      if (a <= 0.012) continue;
      g.globalAlpha = a;
      g.fillStyle = p.color;
      if (p.shape === 'ring') {
        g.strokeStyle = p.color;
        g.lineWidth = Math.max(1, p.size * 0.22);
        g.beginPath(); g.arc(x, y, Math.max(1, p.size), 0, TAU); g.stroke();
      } else if (p.shape === 'leaf') {
        const w = Math.max(1, Math.round(p.size * 1.4)), h = Math.max(1, Math.round(p.size * 0.65));
        const rx = Math.round(x - w / 2), ry = Math.round(y - h / 2);
        g.fillRect(rx, ry, w, h);
        g.fillStyle = 'rgba(255,255,255,0.28)';
        g.fillRect(rx, ry, 1, 1);
      } else if (p.shape === 'smoke') {
        const s = Math.max(1, Math.round(p.size));
        g.fillRect(Math.round(x - s / 2), Math.round(y - s / 2), s, s);
        g.fillRect(Math.round(x - s / 2 - s * 0.45), Math.round(y - s * 0.2), Math.max(1, Math.round(s * 0.7)), Math.max(1, Math.round(s * 0.6)));
      } else if (p.shape === 'spark') {
        const s = Math.max(1, Math.round(p.size));
        if (glowPass) {
          g.globalAlpha = a * 0.26;
          g.fillRect(Math.round(x - s - 1), Math.round(y - s - 1), s * 2 + 3, s * 2 + 3);
          g.globalAlpha = a;
        }
        g.fillRect(Math.round(x - s / 2), Math.round(y - s / 2), s, s);
      } else {
        const s = Math.max(1, Math.round(p.size));
        g.fillRect(Math.round(x - s / 2), Math.round(y - s / 2), s, s);
      }
    }
    g.globalAlpha = 1;
  }

  // ---------- Işık ve karanlık katmanı ----------
  function renderLighting(g, now, camX, camY) {
    const dark = G.darkness;
    if (dark <= 0.012) return;
    const lc = View.lightCanvas, lg = View.lightCtx;
    if (!lc || !lg) return;
    const w = View.w, h = View.h;
    lg.setTransform(1, 0, 0, 1, 0, 0);
    lg.globalAlpha = 1;
    lg.globalCompositeOperation = 'source-over';
    lg.clearRect(0, 0, w, h);
    // Gece gökyüzünün soğuk çivit tonu; derinlik arttıkça koyulaşır
    lg.fillStyle = `rgba(8, 14, 34, ${(dark * 0.86).toFixed(3)})`;
    lg.fillRect(0, 0, w, h);
    lg.globalCompositeOperation = 'destination-out';
    const punch = (wx, wy, radius, strength) => {
      const x = wx - camX, y = wy - camY;
      if (x < -radius || y < -radius || x > w + radius || y > h + radius) return;
      const gr = lg.createRadialGradient(x, y, 0, x, y, radius);
      gr.addColorStop(0, `rgba(0,0,0,${strength})`);
      gr.addColorStop(0.5, `rgba(0,0,0,${strength * 0.78})`);
      gr.addColorStop(0.82, `rgba(0,0,0,${strength * 0.3})`);
      gr.addColorStop(1, 'rgba(0,0,0,0)');
      lg.fillStyle = gr;
      lg.beginPath(); lg.arc(x, y, radius, 0, TAU); lg.fill();
    };
    const flick = Math.sin(now * 7.3) * 0.6 + Math.sin(now * 12.1 + 1.3) * 0.4;
    // Oyuncunun çevresindeki hafif görüş alanı
    punch(G.px, G.py - 12, 42 + flick * 2, 0.5);
    if (G.torchOn) punch(G.px, G.py - 12, currentLightRadius() + flick * 4, 0.98);
    for (const s of G.structures) {
      if (s.id !== 'campfire' || !s.lit || s.fuel <= 0) continue;
      const f2 = Math.sin(now * 9.1 + s.x * 0.37) * 3 + Math.cos(now * 13.7 + s.y * 0.21) * 2;
      punch(s.x, s.y - 12, fireLightRadius(s) + f2, 1);
    }
    lg.globalCompositeOperation = 'source-over';
    g.drawImage(lc, 0, 0);

    // Sıcak ateş / meşale halesi (toplamalı)
    g.save();
    g.globalCompositeOperation = 'lighter';
    for (const s of G.structures) {
      if (s.id !== 'campfire' || !s.lit || s.fuel <= 0) continue;
      const x = s.x - camX, y = s.y - 12 - camY, r = fireLightRadius(s) * 0.5 + Math.sin(now * 8.3 + s.x) * 4;
      if (x < -r || y < -r || x > w + r || y > h + r) continue;
      const gr = g.createRadialGradient(x, y, 0, x, y, r);
      gr.addColorStop(0, `rgba(255,150,60,${(0.36 * dark).toFixed(3)})`);
      gr.addColorStop(0.45, `rgba(255,110,40,${(0.14 * dark).toFixed(3)})`);
      gr.addColorStop(1, 'rgba(255,100,30,0)');
      g.fillStyle = gr; g.beginPath(); g.arc(x, y, r, 0, TAU); g.fill();
    }
    if (G.torchOn) {
      const x = G.px - camX, y = G.py - 12 - camY, r = Math.min(90, currentLightRadius() * 0.5);
      const gr = g.createRadialGradient(x, y, 0, x, y, r);
      gr.addColorStop(0, `rgba(255,182,84,${(0.28 * dark).toFixed(3)})`);
      gr.addColorStop(1, 'rgba(255,150,60,0)');
      g.fillStyle = gr; g.beginPath(); g.arc(x, y, r, 0, TAU); g.fill();
    }
    g.restore();
  }

  // ---------- Yaratık gözleri (karanlık örtüsünün üzerinde parlar) ----------
  function drawCreatureEyes(g, camX, camY, now) {
    for (const c of G.creatures) {
      if (c.alpha <= 0.03) continue;
      const sc = c.type === 'brute' ? 1.25 : 1;
      const h = Math.round(20 * sc);
      const top = Math.round(c.y - h + 4) + (c.lungeT > 0 ? -2 : 0);
      const eyeY = top + 4.8 * sc - camY;
      const pulse = 0.78 + Math.sin(now * 6 + c.seed) * 0.22;
      const rgb = c.type === 'brute' ? '255,132,62' : '255,79,109';
      g.save();
      g.globalCompositeOperation = 'lighter';
      for (const off of [4.4, 9.4]) {
        const sx = c.x + c.flip * off * sc - camX, sy = eyeY;
        if (sx < -16 || sy < -16 || sx > View.w + 16 || sy > View.h + 16) continue;
        const rr = (c.type === 'brute' ? 5.8 : 4.8) * pulse;
        const gr = g.createRadialGradient(sx, sy, 0, sx, sy, rr);
        gr.addColorStop(0, `rgba(${rgb},${(0.8 * c.alpha).toFixed(2)})`);
        gr.addColorStop(0.45, `rgba(${rgb},${(0.3 * c.alpha).toFixed(2)})`);
        gr.addColorStop(1, `rgba(${rgb},0)`);
        g.fillStyle = gr; g.beginPath(); g.arc(sx, sy, rr, 0, TAU); g.fill();
        g.fillStyle = `rgba(255,236,222,${(0.92 * c.alpha).toFixed(2)})`;
        g.fillRect(Math.round(sx - 1), Math.round(sy - 1), 2, 2);
      }
      g.restore();
    }
  }

  // ---------- Yüzen yazılar (toplama bildirimleri, hasar) ----------
  function drawFloaters(g, camX, camY) {
    const fs = G.floaters;
    if (!fs.length) return;
    g.save();
    g.font = '700 8px "Silkscreen", "Courier New", monospace';
    g.textAlign = 'center';
    g.textBaseline = 'middle';
    g.lineJoin = 'round';
    for (const f of fs) {
      const a = clampNum(f.life / (f.maxLife * 0.45), 0, 1);
      const x = Math.round(f.x - camX), y = Math.round(f.y - camY);
      g.globalAlpha = a;
      g.lineWidth = 2.4;
      g.strokeStyle = 'rgba(6, 12, 9, 0.9)';
      g.strokeText(f.text, x, y);
      g.fillStyle = f.color;
      g.fillText(f.text, x, y);
    }
    g.restore();
  }

  // ---------- Oyuncu çizimi (gölge, yürüyüş kareleri, meşale, alet sallama) ----------
  /** Olta kamışı, misina ve şamandıra çizimi (balık tutarken). */
  function drawFishingRig(g, x, y, now) {
    const fi = G.fishing;
    if (!fi) return;
    const dir = DIR_VEC[G.dir] || [0, 1];
    // Kamış elden bakış yönüne uzanır
    const hx = x + dir[0] * 6 + (dir[1] !== 0 ? 5 : 0);
    const hy = y - 12 + dir[1] * 5;
    const tipX = hx + dir[0] * 13 + (dir[1] !== 0 ? 2 : 0);
    const tipY = hy + dir[1] * 13 - 8;
    pxLine(g, hx, hy, tipX, tipY, '#2a1b11', 2);
    pxLine(g, hx, hy, tipX, tipY, '#b78950', 1);
    // Oltaya balık takılınca şamandıra oyuncuya doğru çekilir
    const reel = fi.t <= 0.55 ? 1 - Math.max(0, fi.t) / 0.55 : 0;
    const bx = fi.x + (x - fi.x) * reel * 0.55;
    const by = fi.y - 2 + Math.sin(now * 5) * (reel > 0 ? 0.6 : 1.4) + reel * 5;
    g.save();
    // Misina: sarkan bir eğri
    g.strokeStyle = 'rgba(232,238,230,0.55)';
    g.lineWidth = 1;
    g.beginPath();
    g.moveTo(tipX, tipY);
    g.quadraticCurveTo((tipX + bx) / 2, (tipY + by) / 2 + 8, bx, by);
    g.stroke();
    // Şamandıra (kırmızı-beyaz)
    px(g, bx - 1, by - 4, 3, 5, '#1b130d');
    px(g, bx - 1, by - 4, 2, 2, '#e85a4c');
    px(g, bx - 1, by - 2, 2, 2, '#f2e7d0');
    // Su halkası
    g.strokeStyle = 'rgba(214,240,236,0.35)';
    g.beginPath(); g.ellipse(fi.x, fi.y, 4 + Math.sin(now * 3) * 1.2, 1.6, 0, 0, TAU); g.stroke();
    g.restore();
  }

  function drawPlayerWorld(g, now) {
    const x = Math.round(G.px), y = Math.round(G.py);
    g.save();
    g.fillStyle = 'rgba(6,20,12,0.3)';
    g.beginPath(); g.ellipse(x, y - 1, 6.5, 2.8, 0, 0, TAU); g.fill();
    g.restore();
    const frames = Sprites.player[G.dir] || Sprites.player.down;
    const fr = frames[((G.frame % frames.length) + frames.length) % frames.length];
    const blink = G.invuln > 0 && G.mode === 'playing' && Math.floor(G.invuln * 22) % 2 === 0;
    g.save();
    g.globalAlpha = blink ? 0.45 : 1;
    g.drawImage(fr, x - 8, y - 21);
    g.restore();
    // Dinlenirken yukarı süzülen küçük uyku baloncukları
    if (G.resting && G.mode === 'playing') {
      const ph = (now * 0.85) % 1;
      g.save();
      g.globalAlpha = (1 - ph) * 0.65;
      g.fillStyle = '#cfe8ff';
      const rx = x + 8 + Math.round(Math.sin(ph * 6.2) * 2.2), ry = y - 26 - Math.round(ph * 11);
      g.fillRect(rx, ry, 2, 2);
      g.fillRect(rx + 3, ry - 3 - Math.round(ph * 2), 3, 3);
      g.restore();
    }
    // Yanan ışık eşyası (meşale veya yağ lambası) elde tutulur
    if (G.torchOn) {
      let hx = x + 7, hy = y - 12;
      if (G.dir === 'left') { hx = x - 9; hy = y - 12; }
      else if (G.dir === 'down') { hx = x + 7; hy = y - 10; }
      else if (G.dir === 'up') { hx = x - 9; hy = y - 13; }
      const fl = Math.floor(now * 14) % 3;
      if (G.lightId === 'lantern' || G.lightId === 'gold_lantern') {
        // Yağ lambası / Altın Lamba: metal çerçeve ve sıcak cam (altın lambada parlak altın çerçeve)
        const gold = G.lightId === 'gold_lantern';
        const frameTop = gold ? '#8a6414' : '#2a2118';
        const frameBody = gold ? '#b8860b' : '#3a2a1a';
        const glass = gold ? '#ffe98a' : '#ffcf70';
        const core = gold ? '#fffbe6' : '#fff2b0';
        px(g, hx - 2, hy - 6, 7, 2, frameTop);
        px(g, hx - 1, hy - 4, 5, 7, frameBody);
        px(g, hx, hy - 3, 3, 5, glass);
        px(g, hx + 1, hy - 2, 1, 3, core);
        px(g, hx - 2, hy + 3, 7, 2, frameTop);
        px(g, hx + 1, hy - 8, 1, 2, gold ? '#ffd24a' : '#8f9aa1');
        if (gold) {
          px(g, hx - 2, hy - 6, 7, 1, '#ffd24a');
          px(g, hx - 2, hy + 3, 7, 1, '#ffe98a');
          if (fl === 0) px(g, hx + 4, hy - 7, 1, 1, '#fffbe6');
          else if (fl === 2) px(g, hx - 3, hy - 2, 1, 1, '#fff6c8');
        }
      } else {
        px(g, hx, hy - 2, 2, 9, '#3a2414'); px(g, hx, hy - 2, 1, 8, '#8a5c35');
        px(g, hx - 1, hy - 7 - (fl === 1 ? 1 : 0), 4, 5, '#e8661f');
        px(g, hx, hy - 8 - (fl === 2 ? 1 : 0), 2, 4, '#ffb33c');
        px(g, hx, hy - 6, 2, 2, '#fff0a0');
        if (fl === 0) px(g, hx + 3, hy - 11, 1, 1, '#ffd35c');
        else if (fl === 2) px(g, hx - 2, hy - 12, 1, 1, '#ffb347');
      }
    }
    // Balık tutma: kamış, misina ve şamandıra
    drawFishingRig(g, x, y, now);
    // Alet sallama animasyonu (E ile vururken)
    if (G.swingT > 0 && G.swingTool) {
      const prog = clampNum(1 - G.swingT / 0.24, 0, 1);
      const ease = 1 - Math.pow(1 - prog, 2.2);
      const dirv = DIR_VEC[G.dir] || [0, 1];
      const base = G.dir === 'right' ? 0 : G.dir === 'left' ? Math.PI : G.dir === 'down' ? Math.PI / 2 : -Math.PI / 2;
      const sign = (G.dir === 'left' || G.dir === 'up') ? -1 : 1;
      const ang = base + lerp(-1.25, 0.95, ease) * sign;
      const hx = x + dirv[0] * 5, hy = y - 11 + dirv[1] * 3;
      g.save();
      g.translate(hx, hy);
      g.rotate(ang);
      // Alet kademesine göre baş/bıçak paleti: taş (1), altın (2), elmas (3)
      const tier = G.swingTier || 1;
      const sw = tier === 3
        ? { edge: '#2b4f5c', dark: '#3fa7c4', main: '#8fe9ff', hi: '#f0feff', band: '#c9b98f' }
        : tier === 2
          ? { edge: '#6e4c12', dark: '#c9932b', main: '#ffd24a', hi: '#fff3b0', band: '#ffd24a' }
          : { edge: '#39424b', dark: '#5b666e', main: '#aeb9be', hi: '#e3ebee', band: '#9b6a3c' };
      if (G.swingTool === 'axe') {
        pxLine(g, -3, 0, 11, 0, '#2a1b11', 3); pxLine(g, -2, 0, 10, 0, '#9b6a3c', 1);
        if (tier >= 2) pxLine(g, 1, 0, 3, 0, sw.band, 1);
        px(g, 9, -6, 5, 8, sw.edge); px(g, 10, -5, 3, 6, sw.main); px(g, 10, -5, 2, 4, sw.hi);
      } else if (G.swingTool === 'pickaxe') {
        pxLine(g, -3, 0, 11, 0, '#2a1b11', 3); pxLine(g, -2, 0, 10, 0, '#9b6a3c', 1);
        if (tier >= 2) pxLine(g, 1, 0, 3, 0, sw.band, 1);
        pxLine(g, 8, -5, 12, 0, tier >= 2 ? sw.edge : '#5b666e', 3); pxLine(g, 12, 0, 8, 5, tier >= 2 ? sw.edge : '#5b666e', 3);
        pxLine(g, 9, -4, 12, 0, tier >= 2 ? sw.main : '#c4cccb', 1); pxLine(g, 12, 0, 9, 4, tier >= 2 ? sw.main : '#c4cccb', 1);
        if (tier >= 2) px(g, 12, -1, 1, 2, sw.hi);
      } else if (G.swingTool === 'knife') {
        pxLine(g, -3, 0, 8, 0, '#2a1b11', 3); pxLine(g, -2, 0, 7, 0, '#9b6a3c', 1);
        if (tier >= 2) pxLine(g, 0, 0, 2, 0, sw.band, 1);
        px(g, 7, -2, 6, 3, sw.dark); px(g, 8, -1, 4, 1, sw.hi);
        if (tier >= 2) px(g, 7, -2, 6, 1, sw.main);
      } else if (G.swingTool === 'spear') {
        pxLine(g, -5, 0, 14, 0, '#2a1b11', 3); pxLine(g, -4, 0, 13, 0, '#9b6a3c', 1);
        if (tier >= 2) pxLine(g, 4, 0, 6, 0, sw.band, 1);
        px(g, 13, -2, 4, 4, sw.dark); px(g, 14, -1, 2, 2, sw.hi);
        if (tier >= 3) px(g, 14, -2, 1, 1, sw.main);
      } else if (G.swingTool === 'hand' || G.swingTool === 'gather') {
        g.strokeStyle = 'rgba(255,240,200,0.6)'; g.lineWidth = 1.5;
        g.beginPath(); g.arc(0, 0, 10, -0.9, 0.5); g.stroke();
      }
      g.restore();
    }
  }

  /** Yaratık sprite'ı + gölgesi (taban noktası c.x, c.y). */
  function drawCreatureWorld(g, c) {
    const sc = c.type === 'brute' ? 1.25 : 1;
    const frames = c.type === 'brute' ? Sprites.brute : Sprites.stalker;
    const fr = frames[c.frame % frames.length] || frames[0];
    const w = Math.round(fr.width * sc), h = Math.round(fr.height * sc);
    const hitOff = c.hitT > 0 ? (Math.floor(c.hitT * 60) % 2 ? 2 : -2) : 0;
    const drawX = Math.round(c.x - w / 2) + hitOff, drawY = Math.round(c.y - h + 4) + (c.lungeT > 0 ? -2 : 0);
    g.save();
    g.globalAlpha = 0.32 * c.alpha;
    g.fillStyle = '#06140c';
    g.beginPath(); g.ellipse(c.x, c.y - 1, 10 * sc, 3.2 * sc, 0, 0, TAU); g.fill();
    g.restore();
    // Karanlık aura: yaratığın çevresinde nefes alan mor/kızıl gölge
    {
      const auraR = (c.type === 'brute' ? 27 : 21) + Math.sin(G.t * 5 + c.seed) * 2;
      const ag = g.createRadialGradient(c.x, c.y - 8, 0, c.x, c.y - 8, auraR);
      ag.addColorStop(0, c.type === 'brute' ? 'rgba(140,50,20,0.22)' : 'rgba(70,35,105,0.20)');
      ag.addColorStop(1, 'rgba(10,6,14,0)');
      g.fillStyle = ag;
      g.beginPath(); g.arc(c.x, c.y - 8, auraR, 0, TAU); g.fill();
    }
    g.save();
    g.globalAlpha = c.alpha;
    g.translate(drawX + w / 2, drawY + h / 2);
    g.scale(c.flip, 1);
    g.drawImage(fr, -w / 2, -h / 2, w, h);
    g.restore();
    // Yaralandığında küçük can çubuğu
    if (!c.dead && c.hp < c.maxHp) {
      const bw = 18, bx = Math.round(c.x - bw / 2), by = Math.round(c.y - h - 7);
      g.save();
      g.fillStyle = 'rgba(6,14,10,0.82)'; g.fillRect(bx - 1, by - 1, bw + 2, 4);
      g.fillStyle = '#d95c4c'; g.fillRect(bx, by, Math.max(1, Math.round(bw * (c.hp / c.maxHp))), 2);
      g.restore();
    }
  }

  // ---------- Dünya sahnesi (hem oyun hem menü önizlemesi) ----------
  /** Renk derecelendirmesi, güneş huzmeleri ve bulut gölgeleri: sahneye sıcaklık ve derinlik katar. */
  function renderAtmosphere(g, now) {
    const vw = View.w, vh = View.h;
    const day = 1 - G.darkness;
    g.save();
    if (day > 0.06) {
      // Gündüz: sıcak güneş tonu
      const sun = g.createLinearGradient(0, 0, vw * 0.7, vh);
      sun.addColorStop(0, `rgba(255,214,140,${(0.06 * day).toFixed(3)})`);
      sun.addColorStop(0.55, 'rgba(255,190,110,0.015)');
      sun.addColorStop(1, 'rgba(120,80,30,0)');
      g.fillStyle = sun; g.fillRect(0, 0, vw, vh);
      // Yavaşça kayan ışık huzmeleri
      g.globalCompositeOperation = 'lighter';
      for (let i = 0; i < 3; i++) {
        const x = ((now * (4 + i * 2) + i * 230) % (vw + 300)) - 150;
        const gr = g.createLinearGradient(x, 0, x + 120, vh);
        gr.addColorStop(0, `rgba(255,236,180,${(0.045 * day).toFixed(3)})`);
        gr.addColorStop(1, 'rgba(255,236,180,0)');
        g.fillStyle = gr;
        g.beginPath(); g.moveTo(x, 0); g.lineTo(x + 70, 0); g.lineTo(x + 190, vh); g.lineTo(x + 120, vh); g.closePath(); g.fill();
      }
      g.globalCompositeOperation = 'source-over';
      // Bulut gölgeleri
      for (let i = 0; i < 2; i++) {
        const cx = ((now * (7 + i * 4) + i * 340) % (vw + 380)) - 190;
        const cy = vh * (0.3 + i * 0.3);
        const rg = g.createRadialGradient(cx, cy, 0, cx, cy, 180);
        rg.addColorStop(0, `rgba(8,20,14,${(0.05 * day).toFixed(3)})`);
        rg.addColorStop(1, 'rgba(8,20,14,0)');
        g.fillStyle = rg; g.beginPath(); g.arc(cx, cy, 180, 0, TAU); g.fill();
      }
    }
    // Alacakaranlık ve şafak: sıcak turuncu-mor ton
    const dusk = (G.time >= 1020 && G.time < 1290) || (G.time >= 240 && G.time < 450);
    if (dusk) {
      const k = Math.max(0.25, Math.min(1, G.darkness));
      const gr = g.createLinearGradient(0, 0, 0, vh);
      gr.addColorStop(0, `rgba(120,60,140,${(0.08 * k).toFixed(3)})`);
      gr.addColorStop(0.6, `rgba(255,120,60,${(0.07 * k).toFixed(3)})`);
      gr.addColorStop(1, `rgba(40,20,60,${(0.1 * k).toFixed(3)})`);
      g.fillStyle = gr; g.fillRect(0, 0, vw, vh);
    }
    g.restore();
  }

  /** Yağmur çizgileri ve sis katmanı (ekran uzayı). */
  function renderWeather(g, now) {
    const W = G.weather;
    if (!W || W.fade <= 0.02) return;
    if (W.type === 'rain') {
      g.save();
      g.strokeStyle = `rgba(190,215,225,${(0.34 * W.fade).toFixed(3)})`;
      g.lineWidth = 1;
      const t = now * 0.9;
      for (let i = 0; i < 90; i++) {
        const x = ((i * 97.3 + t * (22 + (i % 5) * 5)) % (View.w + 12)) - 6;
        const y = ((i * 53.7 + t * 330) % (View.h + 24)) - 12;
        g.beginPath(); g.moveTo(x, y); g.lineTo(x - 3, y + 9); g.stroke();
      }
      // Yere düşen damlaların küçük halkaları
      for (let i = 0; i < 24; i++) {
        const ph = (now * 1.4 + i * 0.37) % 1;
        if (ph > 0.55) continue;
        const x = (i * 137.3 + Math.sin(i * 2.1) * 30 + now * 7) % View.w;
        const y = (i * 83.7 + now * 19) % View.h;
        const rr = 1 + ph * 5;
        g.strokeStyle = `rgba(200,225,230,${((1 - ph / 0.55) * 0.2 * W.fade).toFixed(3)})`;
        g.beginPath(); g.ellipse(x, y, rr, rr * 0.38, 0, 0, TAU); g.stroke();
      }
      g.restore();
    } else if (W.type === 'fog') {
      g.save();
      const a = 0.16 * W.fade;
      const gr = g.createLinearGradient(0, 0, 0, View.h);
      gr.addColorStop(0, `rgba(190,200,195,${(a * 0.7).toFixed(3)})`);
      gr.addColorStop(0.5, `rgba(200,208,200,${a.toFixed(3)})`);
      gr.addColorStop(1, `rgba(180,190,185,${(a * 0.8).toFixed(3)})`);
      g.fillStyle = gr; g.fillRect(0, 0, View.w, View.h);
      // Yavaşça sürüklenen sis lekeleri
      for (let i = 0; i < 3; i++) {
        const cx = ((now * (6 + i * 3) + i * 260) % (View.w + 220)) - 110;
        const cy = View.h * (0.3 + i * 0.22);
        const rg = g.createRadialGradient(cx, cy, 0, cx, cy, 180);
        rg.addColorStop(0, `rgba(205,212,205,${(0.09 * W.fade).toFixed(3)})`);
        rg.addColorStop(1, 'rgba(205,212,205,0)');
        g.fillStyle = rg; g.beginPath(); g.arc(cx, cy, 180, 0, TAU); g.fill();
      }
      g.restore();
    }
  }

  function renderScene(now) {
    const g = UI.ctx, world = G.world;
    if (!g || !world || !world.ground) return;
    const vw = View.w, vh = View.h;
    const camX = Math.round(G.renderCamX), camY = Math.round(G.renderCamY);
    g.setTransform(1, 0, 0, 1, 0, 0);
    g.globalAlpha = 1; g.globalCompositeOperation = 'source-over';
    g.imageSmoothingEnabled = false;
    g.fillStyle = '#0f2018'; g.fillRect(0, 0, vw, vh);

    // 1) Önceden çizilmiş zemin (çimen, toprak, kum, su)
    {
      const dx0 = Math.max(0, -camX), dy0 = Math.max(0, -camY);
      const sx0 = Math.max(0, camX), sy0 = Math.max(0, camY);
      const sw = Math.min(vw - dx0, WORLD_PX - sx0), sh = Math.min(vh - dy0, WORLD_PX - sy0);
      if (sw > 0 && sh > 0) g.drawImage(world.ground, sx0, sy0, sw, sh, dx0, dy0, sw, sh);
    }

    // 2) Su yüzeyinde canlı parıltılar
    {
      const tx0 = Math.max(0, Math.floor(camX / TILE)), tx1 = Math.min(N - 1, Math.floor((camX + vw) / TILE));
      const ty0 = Math.max(2, Math.floor(camY / TILE)), ty1 = Math.min(N - 3, Math.floor((camY + vh) / TILE));
      const seed = world.seed;
      for (let ty = ty0; ty <= ty1; ty++) {
        for (let tx = tx0; tx <= tx1; tx++) {
          const i = ty * N + tx;
          if (!world.water[i]) continue;
          const h = hash2(tx, ty, seed + 91);
          if (h < 0.52) continue;
          const tw = Math.sin(now * 1.8 + h * 31);
          if (tw < 0.35) continue;
          const wx = tx * TILE + 2 + Math.floor(hash2(tx + 7, ty, seed + 5) * 11) - camX;
          const wy = ty * TILE + 3 + Math.floor(hash2(tx, ty + 11, seed + 9) * 10) - camY;
          g.fillStyle = `rgba(216, 246, 244, ${(0.2 + (tw - 0.35) * 0.7).toFixed(2)})`;
          g.fillRect(wx, wy, tw > 0.82 ? 3 : 2, 1);
        }
      }
      // Kıyı köpüğü: su kenarına yumuşak, nabız gibi parlayan bir çizgi
      for (let ty = ty0; ty <= ty1; ty++) {
        for (let tx = tx0; tx <= tx1; tx++) {
          const i = ty * N + tx;
          if (!world.water[i]) continue;
          const h = hash2(tx, ty, seed + 131);
          const a = (0.1 + 0.09 * (Math.sin(now * 1.7 + h * 12) * 0.5 + 0.5)).toFixed(2);
          g.fillStyle = `rgba(214, 240, 236, ${a})`;
          const bx = tx * TILE - camX, by = ty * TILE - camY;
          if (tx > 0 && !world.water[i - 1]) g.fillRect(bx, by + 2, 1, TILE - 4);
          if (tx < N - 1 && !world.water[i + 1]) g.fillRect(bx + TILE - 1, by + 2, 1, TILE - 4);
          if (ty > 0 && !world.water[i - N]) g.fillRect(bx + 2, by, TILE - 4, 1);
          if (ty < N - 1 && !world.water[i + N]) g.fillRect(bx + 2, by + TILE - 1, TILE - 4, 1);
        }
      }
    }

    // 3) Derinlik sıralı dünya nesneleri (dünya koordinatlarına çevrilmiş tuval)
    g.save();
    g.translate(-camX, -camY);
    const x0 = camX - 70, x1 = camX + vw + 70, y0 = camY - 130, y1 = camY + vh + 56;
    const list = [];
    // Görünür alandaki dünya nesnelerini topla (menü önizlemesinde de aynı sahne çizilir)
    {
      for (const d of world.decor) {
        if (d.x < x0 || d.x > x1 || d.y < y0 || d.y > y1) continue;
        const spr = decorSprite(d.type, d.variant);
        if (spr) list.push({ y: d.y, kind: 'decor', spr, x: d.x });
      }
      for (const n of world.nodes) {
        if (n.x < x0 || n.x > x1 || n.y < y0 || n.y > y1) continue;
        const spr = nodeSprite(n);
        if (spr) list.push({ y: n.y, kind: 'node', spr, x: n.x, n });
      }
      for (const s of G.structures) {
        if (s.x < x0 || s.x > x1 || s.y < y0 || s.y > y1) continue;
        list.push({ y: s.y, kind: 'struct', s, x: s.x });
      }
      if (G.groundItems.length) {
        for (const gi of G.groundItems) {
          if (gi.x < x0 || gi.x > x1 || gi.y < y0 || gi.y > y1) continue;
          list.push({ y: gi.y + 0.5, kind: 'ground', gi, x: gi.x });
        }
      }
      for (const c of G.creatures) {
        if (c.x < x0 - 30 || c.x > x1 + 30 || c.y < y0 || c.y > y1) continue;
        list.push({ y: c.y, kind: 'creature', c, x: c.x });
      }
      list.push({ y: G.py, kind: 'player', x: G.px });
    }
    list.sort((a, b) => a.y - b.y);

    for (let k = 0; k < list.length; k++) {
      const it = list[k];
      if (it.kind === 'decor' || it.kind === 'node') {
        const spr = it.spr;
        let ox = Math.round(it.x - spr.width / 2), oy = Math.round(it.y - spr.height + 3);
        if (it.kind === 'node') {
          const n = it.n;
          if (n.hitT > 0) {
            n.hitT = Math.max(0, n.hitT - 0.016);
            ox += Math.floor(n.hitT * 60) % 2 ? 1 : -1;
            oy -= 1;
          }
          // Etkileşim hedefi olan kaynağın altında hafif parlayan halka
          const tg = G.interactTarget;
          if (tg && tg.kind === 'node' && tg.node === n && G.mode === 'playing') {
            g.save();
            g.strokeStyle = `rgba(255, 240, 190, ${(0.35 + Math.sin(now * 6) * 0.18).toFixed(2)})`;
            g.lineWidth = 1.2;
            g.beginPath(); g.ellipse(n.x, n.y - 1, 11, 4.2, 0, 0, TAU); g.stroke();
            g.restore();
          }
        }
        // Nesnenin tabanına yumuşak gölge: sahneye derinlik katar
        g.save();
        g.fillStyle = 'rgba(6,16,10,0.22)';
        g.beginPath();
        g.ellipse(it.x, it.y + 1, Math.min(16, spr.width * 0.28), Math.min(5, spr.width * 0.09), 0, 0, TAU);
        g.fill();
        g.restore();
        g.drawImage(spr, ox, oy);
      } else if (it.kind === 'struct') {
        const s = it.s;
        if (s.id === 'campfire') {
          // Şenlik ateşi daha büyük çizilir
          const scale = s.big ? 1.38 : 1;
          g.save();
          if (scale !== 1) { g.translate(s.x, s.y + 3); g.scale(scale, scale); g.translate(-s.x, -(s.y + 3)); }
          const base = Sprites.fireBase;
          g.drawImage(base, Math.round(s.x - base.width / 2), Math.round(s.y - base.height + 3));
          if (s.lit && s.fuel > 0) {
            const fr = Sprites.fireFrames;
            const fi = Math.floor(now * 11 + s.x * 0.13) % fr.length;
            const sputter = s.fuel < 45 && (Math.floor(now * 14 + s.y) % 4 === 0);
            if (!sputter) {
              const f = fr[fi];
              g.drawImage(f, Math.round(s.x - f.width / 2), Math.round(s.y - f.height + 3));
            }
          }
          g.restore();
        } else if (s.id === 'shelter') {
          const sp = Sprites.world.shelter[0];
          g.drawImage(sp, Math.round(s.x - sp.width / 2), Math.round(s.y - sp.height + 3));
        } else if (s.id === 'trap') {
          // Kazıklı tuzak: ahşap taban, metal kazıklar ve kalan dayanıklılık noktaları
          const baseY = s.y + 2;
          px(g, s.x - 10, baseY - 3, 20, 4, '#2a1b11');
          px(g, s.x - 9, baseY - 3, 18, 2, '#6e4a2b');
          for (let i = 0; i < 3; i++) {
            const sx = s.x - 7 + i * 7;
            px(g, sx, baseY - 14, 3, 12, '#1b130d');
            px(g, sx, baseY - 14, 2, 10, '#b8c0c8');
            px(g, sx, baseY - 14, 1, 3, '#e3ebee');
          }
          for (let i = 0; i < Math.min(6, s.uses || 0); i++) px(g, s.x - 6 + i * 2, baseY + 2, 1, 1, '#a8e07a');
        }
        // Seçili hedef kamp ateşi için taban halkası
        const tg = G.interactTarget;
        if (tg && tg.kind === 'fire' && tg.struct === s && G.mode === 'playing') {
          g.save();
          g.strokeStyle = `rgba(255, 200, 120, ${(0.4 + Math.sin(now * 6) * 0.18).toFixed(2)})`;
          g.lineWidth = 1.2;
          g.beginPath(); g.ellipse(s.x, s.y, 15, 6, 0, 0, TAU); g.stroke();
          g.restore();
        }
      } else if (it.kind === 'ground') {
        const gi = it.gi;
        const bob = Math.round(Math.sin(now * 3 + gi.x * 0.7) * 1.5);
        g.save();
        g.fillStyle = 'rgba(6,20,12,0.28)';
        g.beginPath(); g.ellipse(gi.x, gi.y + 1, 6, 2.2, 0, 0, TAU); g.fill();
        g.restore();
        g.drawImage(groundIcon(gi.id), Math.round(gi.x - 8), Math.round(gi.y - 16 + bob));
      } else if (it.kind === 'creature') {
        drawCreatureWorld(g, it.c);
      } else if (it.kind === 'player') {
        drawPlayerWorld(g, now);
      }
    }
    // Işıksız (normal) parçacıklar: toz, talaş, duman, yapraklar
    renderParticles(g, camX, camY, false);
    g.restore();

    // 4) Karanlık örtüsü ve ışık kaynakları
    renderLighting(g, now, camX, camY);

    // 5) Karanlığın üzerinde parlayanlar: kıvılcımlar, ateş böcekleri, gözler, yazılar
    g.save();
    g.globalCompositeOperation = 'lighter';
    renderParticles(g, camX, camY, true);
    g.restore();
    drawCreatureEyes(g, camX, camY, now);
    drawFloaters(g, camX, camY);

    // 6) Renk derecelendirmesi ve atmosfer
    renderAtmosphere(g, now);

    // 7) Ana menüde sıcak akşamüstü tonu
    if (G.mode === 'menu') {
      g.save();
      g.fillStyle = 'rgba(255, 148, 68, 0.075)';
      g.fillRect(0, 0, vw, vh);
      const gr = g.createLinearGradient(vw * 0.45, 0, vw, vh * 0.8);
      gr.addColorStop(0, 'rgba(255, 190, 110, 0.10)');
      gr.addColorStop(1, 'rgba(255, 120, 60, 0)');
      g.fillStyle = gr; g.fillRect(0, 0, vw, vh);
      g.restore();
    }

    // 8) Hava durumu efektleri (yağmur / sis)
    renderWeather(g, now);
  }

  // ======================================================================
  // 10) GİRDİLER, ANA DÖNGÜ, KURULUM
  // ======================================================================
  function isTypingTarget(e) {
    const t = e.target;
    return !!(t && (t.tagName === 'INPUT' || t.tagName === 'TEXTAREA' || t.tagName === 'SELECT' || t.isContentEditable));
  }
  /** Basılı tuşları ve dokunmatik girdileri bırakır (pencere odağı kaybolunca). */
  function clearInputs() {
    Keys.up = Keys.down = Keys.left = Keys.right = false;
    Keys.sprint = false; Keys.rest = false;
    G.interactHeld = false; G.restHeld = false;
  }
  function pauseSavedMessage() { return `Kaydedildi · Gün ${G.day}, ${timeString(G.time)}`; }

  function handleKeyDown(e) {
    if (isTypingTarget(e)) return;
    const c = e.code;
    if (c === 'Escape') {
      e.preventDefault();
      if (G.transitioning) return;
      if (G.lookOpen) { closeLookMenu(); return; }
      if (G.submodal === 'settings') { closeSettings(); return; }
      if (G.submodal === 'confirm') { closeConfirm(false); return; }
      if (G.mode === 'playing') {
        if (G.modal === 'inventory' || G.modal === 'craft' || G.modal === 'quests' || G.modal === 'admin' || G.modal === 'pause') closeModal();
        else if (!G.modal) openModal('pause');
      }
      return;
    }
    // Yönetici paneli: F8 veya ~ ile her an açılır / kapanır
    if (c === 'F8' || c === 'Backquote') {
      e.preventDefault();
      if (G.transitioning) return;
      if (G.modal === 'admin') closeModal();
      else if (G.mode === 'playing') openModal('admin');
      return;
    }
    if (G.submodal) return;
    if (G.mode !== 'playing') return;
    if (G.modal) {
      // Kısayollar her pencereden çalışır: aynı tuş kapatır, başka tuş ilgili pencereye geçirir
      if (c === 'KeyI') { e.preventDefault(); G.modal === 'inventory' ? closeModal() : openModal('inventory'); }
      else if (c === 'KeyC') { e.preventDefault(); G.modal === 'craft' ? closeModal() : openModal('craft'); }
      else if (c === 'KeyJ') { e.preventDefault(); G.modal === 'quests' ? closeModal() : openModal('quests'); }
      return;
    }
    Sound.unlock();
    switch (c) {
      case 'KeyW': case 'ArrowUp': Keys.up = true; e.preventDefault(); break;
      case 'KeyS': case 'ArrowDown': Keys.down = true; e.preventDefault(); break;
      case 'KeyA': case 'ArrowLeft': Keys.left = true; e.preventDefault(); break;
      case 'KeyD': case 'ArrowRight': Keys.right = true; e.preventDefault(); break;
      case 'ShiftLeft': case 'ShiftRight': Keys.sprint = true; break;
      case 'KeyR': Keys.rest = true; e.preventDefault(); break;
      case 'KeyE': if (!e.repeat) { G.interactHeld = true; tryInteract(); } e.preventDefault(); break;
      case 'KeyF': if (!e.repeat) useSelectedHotbar(); e.preventDefault(); break;
      case 'KeyI': if (!e.repeat) openModal('inventory'); break;
      case 'KeyC': if (!e.repeat) openModal('craft'); break;
      case 'KeyJ': if (!e.repeat) openModal('quests'); break;
      case 'Digit1': case 'Digit2': case 'Digit3': case 'Digit4': case 'Digit5': case 'Digit6': case 'Digit7': case 'Digit8': case 'Digit9': case 'Digit0': {
        if (!e.repeat) {
          const idx = c === 'Digit0' ? 9 : Number(c.slice(5)) - 1;
          const slots = getHotbarSlots();
          if (idx < slots.length) { G.hotIndex = idx; Sound.play('ui'); updateHotbarSelection(slots); }
        }
        break;
      }
      case 'Space': e.preventDefault(); if (!e.repeat) performAttack(); break;
      case 'KeyP': if (!e.repeat) cookFish(); e.preventDefault(); break;
      default: break;
    }
  }
  function handleKeyUp(e) {
    switch (e.code) {
      case 'KeyW': case 'ArrowUp': Keys.up = false; break;
      case 'KeyS': case 'ArrowDown': Keys.down = false; break;
      case 'KeyA': case 'ArrowLeft': Keys.left = false; break;
      case 'KeyD': case 'ArrowRight': Keys.right = false; break;
      case 'ShiftLeft': case 'ShiftRight': Keys.sprint = false; break;
      case 'KeyR': Keys.rest = false; break;
      case 'KeyE': G.interactHeld = false; break;
      default: break;
    }
  }

  // ---------- Dokunmatik kontroller ----------
  function updateTouchVisual() {
    setClass(UI['touch-run'], 'held', !!G.touchRun);
    setClass(UI['touch-rest'], 'held', !!G.touchRest);
  }
  function applyJoystickVector(dx, dy, max) {
    const nx = dx / max, ny = dy / max;
    const dead = 0.18;
    Touch.joyX = Math.abs(nx) < dead ? 0 : clamp(nx, -1, 1);
    Touch.joyY = Math.abs(ny) < dead ? 0 : clamp(ny, -1, 1);
    const knob = UI['touch-knob'];
    if (knob) knob.style.transform = `translate(${Math.round(dx)}px, ${Math.round(dy)}px)`;
  }
  function touchJoyMove(e) {
    const max = 34;
    let dx = e.clientX - Touch.joyCX, dy = e.clientY - Touch.joyCY;
    const len = Math.hypot(dx, dy);
    if (len > max) { dx = dx / len * max; dy = dy / len * max; }
    applyJoystickVector(dx, dy, max);
  }
  function touchJoyEnd(e) {
    if (Touch.joyId === null) return;
    if (e && e.pointerId !== undefined && e.pointerId !== Touch.joyId) return;
    Touch.joyId = null;
    Touch.joyX = 0; Touch.joyY = 0;
    const knob = UI['touch-knob'];
    if (knob) knob.style.transform = 'translate(0px, 0px)';
  }
  function setupTouch() {
    const hasTouch = ('ontouchstart' in window) || (navigator.maxTouchPoints || 0) > 0;
    if (hasTouch) document.body.classList.add('is-touch');
    // Dokunmatik ekranlı cihazlarda ilk dokunuşta kontrolleri etkinleştir
    window.addEventListener('touchstart', () => document.body.classList.add('is-touch'), { passive: true, once: true });
    const joy = UI['touch-joystick'];
    if (joy) {
      joy.addEventListener('pointerdown', (e) => {
        e.preventDefault();
        Sound.unlock();
        if (G.mode !== 'playing' || G.modal || G.submodal) return;
        Touch.joyId = e.pointerId;
        const r = joy.getBoundingClientRect();
        Touch.joyCX = r.left + r.width / 2; Touch.joyCY = r.top + r.height / 2;
        try { joy.setPointerCapture(e.pointerId); } catch (err) { /* desteklenmiyorsa yok say */ }
        touchJoyMove(e);
      });
      joy.addEventListener('pointermove', (e) => {
        if (Touch.joyId !== null && e.pointerId === Touch.joyId) { e.preventDefault(); touchJoyMove(e); }
      });
      joy.addEventListener('pointerup', touchJoyEnd);
      joy.addEventListener('pointercancel', touchJoyEnd);
      joy.addEventListener('lostpointercapture', touchJoyEnd);
    }
    const clickBtn = (el, fn) => {
      if (!el) return;
      el.addEventListener('click', (e) => {
        e.preventDefault(); Sound.unlock();
        if (G.mode !== 'playing' || G.submodal) return;
        fn();
      });
    };
    clickBtn(UI['touch-inv'], () => openModal('inventory'));
    clickBtn(UI['touch-craft'], () => openModal('craft'));
    clickBtn(UI['touch-use'], () => useSelectedHotbar());
    clickBtn(UI['touch-run'], () => {
      if (G.modal) return;
      G.touchRun = !G.touchRun; Sound.play('ui'); updateTouchVisual();
      if (G.touchRun) toast('Koşu açık: enerjin azalır, Shift gibi hızlanırsın.', 'energy', 'info', 2200);
    });
    clickBtn(UI['touch-rest'], () => {
      if (G.modal) return;
      G.touchRest = !G.touchRest; Sound.play('ui'); updateTouchVisual();
    });
    const inter = UI['touch-interact'];
    if (inter) {
      const release = () => { G.interactHeld = false; inter.classList.remove('held'); };
      inter.addEventListener('pointerdown', (e) => {
        e.preventDefault(); Sound.unlock();
        if (G.mode !== 'playing' || G.modal || G.submodal) return;
        G.interactHeld = true; inter.classList.add('held');
        try { inter.setPointerCapture(e.pointerId); } catch (err) { /* yok say */ }
        tryInteract();
      });
      inter.addEventListener('pointerup', release);
      inter.addEventListener('pointercancel', release);
      inter.addEventListener('lostpointercapture', release);
      inter.addEventListener('contextmenu', (e) => e.preventDefault());
    }
  }

  // ---------- Düğme ve ayar bağlantıları ----------
  function bindUI() {
    // Ana menü
    UI['btn-new-game'].addEventListener('click', () => {
      Sound.unlock();
      if (G.transitioning) return;
      Sound.play('ui');
      const raw = UI['seed-input'] ? UI['seed-input'].value.replace(/[^0-9]/g, '') : '';
      const seed = raw ? Number(raw) : 0;
      const go = () => transitionTo(() => startNewRun(seed));
      if (readSaveInfo()) {
        openConfirm({
          title: 'Yeni Oyuna Başla?',
          text: 'Mevcut orman kaydın silinecek ve yeni bir ormanda doğacaksın. Bu işlem geri alınamaz.',
          yes: 'Yeni Başla', no: 'Vazgeç', onYes: go
        });
      } else go();
    });
    UI['btn-continue'].addEventListener('click', () => {
      Sound.unlock();
      if (G.transitioning) return;
      const save = readSaveInfo();
      if (!save) { refreshMenuSaveInfo(); Sound.play('deny'); return; }
      Sound.play('ui');
      transitionTo(() => startRunFromSave(save));
    });
    UI['btn-menu-settings'].addEventListener('click', () => openSettings('menu'));
    // Karakter görünümü penceresi (ana menü)
    UI['btn-appearance'].addEventListener('click', openLookMenu);
    UI['btn-appearance-close'].addEventListener('click', closeLookMenu);
    UI['btn-appearance-done'].addEventListener('click', closeLookMenu);

    // Sol tık / dokunma: mızrak savur
    UI['game-canvas'].addEventListener('pointerdown', (e) => {
      if (G.mode !== 'playing' || G.modal || G.submodal) return;
      e.preventDefault();
      performAttack();
    });

    // Fare tekerleği: hızlı çubuktaki eşyalar arasında seçim yap (1-10)
    window.addEventListener('wheel', (e) => {
      if (G.mode !== 'playing' || G.modal || G.submodal) return;
      const slots = getHotbarSlots();
      if (slots.length < 2) return;
      e.preventDefault();
      const dir = e.deltaY > 0 ? 1 : -1;
      G.hotIndex = (G.hotIndex + dir + slots.length) % slots.length;
      updateHotbarSelection(slots);
      Sound.unlock(); Sound.play('ui');
    }, { passive: false });

    // Envanter
    UI['btn-use-item'].addEventListener('click', () => { Sound.unlock(); useInventorySelection(); });
    UI['btn-drop-item'].addEventListener('click', () => { Sound.unlock(); dropSelectedItem(); });

    // Duraklatma
    UI['btn-pause-resume'].addEventListener('click', () => closeModal());
    UI['btn-pause-save'].addEventListener('click', () => {
      if (saveGame(true)) {
        Sound.play('save');
        setPauseSaveState(pauseSavedMessage(), 'saved');
      }
    });
    UI['btn-pause-quests'].addEventListener('click', () => openModal('quests'));
    UI['btn-pause-admin'].addEventListener('click', () => openModal('admin'));
    UI['btn-pause-settings'].addEventListener('click', () => openSettings('pause'));
    UI['btn-pause-menu'].addEventListener('click', () => {
      openConfirm({
        title: 'Ana Menüye Dönülsün mü?',
        text: 'İlerlemen kaydedilecek. Daha sonra "Devam Et" ile kaldığın yerden sürdürebilirsin.',
        yes: 'Kaydet ve Çık', no: 'Vazgeç',
        onYes: () => {
          if (G.mode !== 'playing') return;
          saveGame(true);
          Sound.play('save');
          transitionTo(() => enterMenu());
        }
      });
    });

    // Oyun sonu
    UI['btn-gameover-retry'].addEventListener('click', () => {
      Sound.unlock();
      if (G.transitioning) return;
      Sound.play('ui');
      transitionTo(() => startNewRun());
    });
    UI['btn-gameover-menu'].addEventListener('click', () => {
      Sound.unlock();
      if (G.transitioning) return;
      Sound.play('ui');
      transitionTo(() => enterMenu());
    });

    // Onay penceresi
    UI['confirm-yes'].addEventListener('click', () => closeConfirm(true));
    UI['confirm-no'].addEventListener('click', () => closeConfirm(false));

    // Pencere kapatma düğmeleri (data-close)
    $$('[data-close]').forEach((btn) => btn.addEventListener('click', () => {
      const k = btn.dataset.close;
      if (k === 'settings') closeSettings();
      else closeModal();
      Sound.unlock();
    }));

    // Ayarlar
    UI['set-music'].addEventListener('input', () => {
      Settings.music = clamp(Math.round(Number(UI['set-music'].value) || 0), 0, 100);
      setText(UI['set-music-val'], String(Settings.music));
      applyAudioSettings();
      saveSettings();
    });
    UI['set-sfx'].addEventListener('input', () => {
      Settings.sfx = clamp(Math.round(Number(UI['set-sfx'].value) || 0), 0, 100);
      setText(UI['set-sfx-val'], String(Settings.sfx));
      applyAudioSettings();
      saveSettings();
    });
    UI['set-mute'].addEventListener('click', () => {
      Settings.muted = !Settings.muted;
      syncSettingsUI(); saveSettings();
      Sound.unlock();
      if (!Settings.muted) Sound.play('ui');
    });
    UI['set-sfx'].addEventListener('change', () => { Sound.unlock(); Sound.play('ui'); });
    UI['set-shake'].addEventListener('click', () => {
      Settings.shake = !Settings.shake;
      if (!Settings.shake) G.shake = 0;
      syncSettingsUI(); saveSettings(); Sound.unlock(); Sound.play('ui');
    });
    UI['set-minimap'].addEventListener('click', () => {
      Settings.minimap = !Settings.minimap;
      syncSettingsUI(); saveSettings(); Sound.play('ui');
    });
    UI['btn-fullscreen'].addEventListener('click', () => { Sound.unlock(); toggleFullscreen(); });
    document.addEventListener('fullscreenchange', () => {
      if (UI['btn-fullscreen']) UI['btn-fullscreen'].textContent = document.fullscreenElement ? 'Tam Ekrandan Çık' : 'Tam Ekran';
    });

    // Dikey ekran önerisi: dokununca kapanır, oyun dikey düzende de oynanabilir kalır
    if (UI['rotate-hint']) UI['rotate-hint'].addEventListener('click', () => UI['rotate-hint'].classList.add('dismissed'));

    // Klavye
    window.addEventListener('keydown', handleKeyDown);
    window.addEventListener('keyup', handleKeyUp);
    window.addEventListener('blur', clearInputs);

    // Pencere / sayfa olayları: kayıt ve boyutlandırma
    document.addEventListener('visibilitychange', () => {
      if (document.hidden) {
        clearInputs();
        if (G.mode === 'playing' && G.world) saveGame(true);
      }
    });
    window.addEventListener('pagehide', () => { if (G.mode === 'playing' && G.world) saveGame(true); });
    window.addEventListener('beforeunload', () => { if (G.mode === 'playing' && G.world) saveGame(true); });
    window.addEventListener('resize', () => { resizeView(); });
    window.addEventListener('orientationchange', () => { setTimeout(resizeView, 220); });
  }

  // ---------- Ana oyun döngüsü (requestAnimationFrame + delta zaman) ----------
  let lastNow = 0;
  let loopErrors = 0;
  function gameLoop(ts) {
    requestAnimationFrame(gameLoop);
    const now = ts / 1000;
    let dt = lastNow ? now - lastNow : 0.016;
    lastNow = now;
    if (dt < 0) dt = 0;
    if (dt > 0.05) dt = 0.05; // sekme arka plandan dönünce zaman sıçramasını önle
    try {
      Sound.updateMusic(G.mode === 'playing' ? (isSimRunning() ? 'game' : 'menu') : G.mode, G.darkness, dt);
      if (G.mode === 'playing') {
        // Simülasyon yalnızca oyun açıkken ve hiçbir pencere açık değilken ilerler
        if (isSimRunning()) updatePlaying(dt);
        updateCamera(dt);
        updateHud();
        updatePromptUI();
        updateRestChip();
        updateDangerBanner();
        renderHotbar();
        if (document.body.classList.contains('is-touch')) updateTouchVisual();
        if (now - minimapLastT > 0.085) {
          minimapLastT = now;
          if (Settings.minimap) renderMinimap();
        }
      } else if (G.mode === 'menu') {
        updateMenuPreview(dt);
      } else {
        // Ölüm sonrası: yaratıklar ve parçacıklar sönümlenir, kamera oyuncuda kalır
        G.t += dt;
        updateCreatures(dt);
        updateParticles(dt);
        updateCamera(dt);
      }
      renderScene(now);
    } catch (err) {
      // Tek karelik bir hata oyunu tamamen durdurmasın; konsola yaz ve devam et
      if (loopErrors++ < 5) console.error('Oyun döngüsü hatası:', err);
    }
  }

  // ---------- Başlatma ----------
  function boot() {
    cacheUI();
    hydrateIcons();
    // Görünüm ayarları sprite'lar kurulmadan önce yüklenir
    loadSettings();
    Character = normalizeLook(Settings.appearance);
    buildSprites();
    drawPortrait();
    drawLookPreviews();
    applyAudioSettings();
    resizeView();
    syncSettingsUI();
    bindUI();
    setupTouch();
    enterMenu();
    requestAnimationFrame(gameLoop);
  }

  // ---------- Geliştirici / hata ayıklama arayüzü ----------
  window.Wildwood = {
    get state() { return G; },
    get world() { return G.world; },
    get view() { return View; },
    items: ITEMS, recipes: RECIPES, nodeInfo: NODE_INFO,
    newGame() { startNewRun(); },
    menu() { enterMenu(); },
    save() { return saveGame(true); },
    give(id, n = 1) { addItem(id, n); onInventoryChanged(); },
    teleport(x, y) { G.px = clamp(x, 20, WORLD_PX - 20); G.py = clamp(y, 20, WORLD_PX - 20); G.cam.init = false; },
    setTime(min) { G.time = ((Number(min) % 1440) + 1440) % 1440; G.darkness = darknessAt(G.time); G.phase = phaseAt(G.time); G.prevPhase = G.phase; },
    hurt(n = 10) { G.invuln = 0; return damagePlayer(n); },
    craft(id) { return craftRecipe(id); },
    use() { useSelectedHotbar(); },
    interact() { G.harvestCd = 0; tryInteract(); },
    refine() { return refineGold(); },
    sleep() { G.sleepCd = 0; sleepInCabin(); },
    spawnCreature() { return trySpawnCreature(); }
  };

  if (document.readyState === 'loading') document.addEventListener('DOMContentLoaded', boot);
  else boot();
})();
