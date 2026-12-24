# Wildwood Survival

> **Durum: Geliştirme aşamasında (WIP)**  
> Bu proje aktif olarak geliştiriliyor. Oynanabilir bir sürüm var, ama mekanikler, denge, içerik ve görsel cilalar üzerinde çalışmaya devam ediyoruz.

Tarayıcıda çalışan, **tamamen çevrimdışı** oynanabilen pixel-art hayatta kalma oyunu. Kurulum/sunucu gerektirmez; `index.html` dosyasını açman yeter.

## Şu anki özellikler

- **Prosedürel orman dünyası:** Ağaçlar, kayalar, çalılar, lif otları, göl, kulübe ve keşif bölgeleri.
- **Hayatta kalma döngüsü:** Can, açlık, enerji; gündüz/gece döngüsü; gece ortaya çıkan Gölge Dişleri.
- **Toplama ve üretim:** Odun, taş, dal, lif, meyve, balık; kamp ateşi, barınak, aletler, tuzak, yemek ve iksirler.
- **Kademeli alet sistemi (WIP):** Taş → Altın → Elmas balta/kazma/bıçak.
  - Altın damarını taş kazma kırabilir.
  - Elmas damarı için altın kazma gerekir.
  - Altın cevheri, yanan kamp ateşinin yanında **2 cevher + 1 odun** ile külçeye dökülür.
  - Üst kademe aletler daha hızlıdır ve daha fazla kaynak verir.
- **Savaş/savunma:** Tahta/taş/elmas mızrak, duman bombası, kazıklı tuzak, kamp ateşi güvenli alanı.
- **Görev zinciri:** 22 görevle ilerleyen tarif açılımları (balıkçılık, altın/elmas çağı, gece nöbeti vb.).
- **Kayıt sistemi:** Tarayıcı `localStorage` ile otomatik/manuel kayıt; eski kayıtlarla uyumlu kalmaya dikkat edilir.
- **Yönetici paneli (F8 / ~):** Test ve dengeleme için ışınlanma, eşya verme, zaman/hava, görev tamamlama.
- **Dokunmatik destek:** Mobil joystick ve eylem düğmeleri.
- **Pixel-art + Web Audio:** Harici görsel/ses dosyası yok; çizimler ve sesler prosedürel.

## Nasıl çalıştırılır

### En kolay yol
- `index.html` dosyasını çift tıklayıp tarayıcıda aç.

### Yerel sunucu ile (önerilen)
```bash
python -m http.server 8765 --bind 127.0.0.1
```
Sonra tarayıcıda `http://127.0.0.1:8765/` adresini aç.

## Kontroller

| Tuş | İşlev |
|---|---|
| WASD / Ok tuşları | Hareket |
| Shift | Koş |
| E | Topla / etkileşim |
| F | Seçili eşyayı kullan / külçe dök / pişir |
| R | Dinlen |
| 1–8 | Hızlı eşya seçimi |
| I | Envanter |
| C | Üretim |
| J | Görev günlüğü |
| M / + / - | Harita büyüt/küçült |
| F8 veya `~` | Yönetici paneli |
| Esc | Duraklat / kapat |

Mobilde ekrandaki joystick ve düğmeler kullanılabilir.

## Geliştirme notları (WIP)

Bu repo bilinçli olarak “bitmiş ürün” değil, **devam eden proje** olarak paylaşılıyor. Planlanan/üzerinde çalışılabilecek alanlar:

- Dengeleme (gece zorluğu, kaynak oranları, görev temposu)
- Daha fazla biyom, yapı ve düşman çeşidi
- Daha fazla zanaat/ilerleme içeriği
- Ses/görsel polish ve performans iyileştirmeleri
- Daha kapsamlı mobil UX iyileştirmeleri

## Proje yapısı

```text
WildwoodSurvival/
├─ index.html      # Oyun arayüzü
├─ style.css       # UI ve stil
├─ game.js         # Oyun motoru / mantık
└─ assets/
   └─ fonts/       # Yerel pixel font dosyaları
```

## Lisans

Henüz bir lisans eklenmedi. (Geliştirme sırasında netleştirilecek.)
