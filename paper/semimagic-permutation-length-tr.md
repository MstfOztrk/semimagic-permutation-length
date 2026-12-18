# Modüler yarı sihirli matrislerde permütasyon uzunluğu için genel sınırlar

Mustafa Öztürk · 18 Aralık 2026 · Ön baskı, ikinci sürüm

### Özet

Mod $m$ altında $n$ boyutlu her yarı sihirli matris için kaç katsayılı permütasyon matrisi yeterlidir? En kötü durumda $(2-2/m)n+52m$ terimin yettiğini gösteriyoruz. Hata payı modla doğrusal büyüdüğü için sonuç, modun da arttığı dizileri kapsıyor. Seçilen her satırın son hücresine en az bir katkıyı zorlayarak alt sınırı güçlendiriyoruz. Dört ve üzerindeki her çift modda baş terimi yukarı yuvarlamanın yetersiz kaldığı sonsuz sayıda boyut buluyoruz.

## 1. Problem ve ana sonuçlar

$m\geq 2$, $n\geq 1$ ve $R=\mathbb{Z}/m\mathbb{Z}$ olsun. Tüm satır ve sütun toplamları aynı olan matrise yarı sihirli diyelim. Birleri $(i,\pi(i))$ konumlarında bulunan permütasyon matrisini $P_\pi$ ile gösterelim. $R$ üzerinde $n\times n$ boyutlu yarı sihirli $A$ matrisi için

$$
\beta_m(A)=\min\{r:A=\sum_{j=1}^r c_jP_{\pi_j},\ c_j\in R\},\qquad B_m(n)=\max_A\beta_m(A).
$$

tanımlarını kullanalım. Tekrarlanan permütasyonları birleştirip sıfır katsayıları silmek minimumu değiştirmez. Bu sorunu Leep ve Myerson [1], mod 3 özel durumunu Myerson [2], ilgili modüler soruları ise Brualdi ve Meyer [3, 4] ele aldı.

**Teorem 1.** $u=\min(m,n)$ olsun. Hem asal hem bileşik modlar için şu sınırlar geçerlidir.

$$
\left\lceil\frac{(2n-1)(u-1)}{u}\right\rceil\leq B_m(n)\leq\left\lfloor\frac{2(m-1)n}{m}+52m\right\rfloor.
$$

**Teorem 2.** $h\geq 2$ ve $t\geq 6h+4$ için fark şu aralıktadır.

$$
1\leq B_{2h}(ht)-(2h-1)t\leq104h.
$$

Üst uç Teorem 1’den gelir. Alt uç, yukarı yuvarlama kuralının genel olarak geçersiz olduğunu gösterir. Sabitlerin en iyi değerlerini bilmiyoruz.

---

## 2. Son sütundan gelen alt sınır

$N=n-1$ olsun. $N$ kalıntısının $R$ içinde çarpımsal tersi varsa $d=0$, yoksa $d=1$ seçelim. Her iki durumda da sıfırdan farklı her $a$ için $d-Na\neq 0$ olur. İkinci durumda eşitlik $N$ için bir ters verirdi. $1\leq i\leq N$ için $i$. satırın ilk $N$ hücresine $i$, son hücresine $d-Ni$ yazalım. Son satırı sütun toplamları $d$ olacak biçimde tamamlayalım. Bu satırın toplamı da $nd-Nd=d$ olur.

$r$ terimli gösterimde $a$ katsayılı terimlerin sayısı $C_a$ olsun. Bir permütasyonun bir hücreyi seçmesine katkı diyelim. Değeri $a\neq 0$ olan hücrede katkı sayısı ile $a$ katsayılı katkı sayısının toplamı en az ikidir. Tek katkı varsa katsayısı $a$ olmalıdır. İlk $u-1$ satırın her birinde son hücre de en az bir katkı gerektirir. Her terim her satıra bir kez katkıda bulunur. Böylece

$$
2N+1\leq r+C_a,\qquad (u-1)(2N+1)\leq (u-1)r+\sum_{a=1}^{u-1}C_a\leq ur.
$$

Alt sınır buradan çıkar. $m\mid n$ ise seçilen satırlar sabittir ve $2n-1$ yerine $2n$ alınabilir. $m\geq n$ için genel alt sınır yukarı yuvarlandığında $2n-2$ olur.

### İki tamamlama ilkesi

**Düzenli tamamlama.** Satır veya sütuna hat diyelim. Toplamları eşit, negatif olmayan tam sayı satır ve sütun kotalarını doldurmak için pozitif kalan iki kotanın küçüğünü kesişimlerine yazıp tekrarlayabiliriz. Böylece hat toplamları en çok $p$ olan negatif olmayan tam sayı matrisini tüm toplamlar $p$ olacak biçimde tamamlarız. Hall teoremi [5] ile $p$ permütasyona ayırırız. $p>0$ iken $k$ satır, kapasitesi $p$ olan sütunlara $kp$ birim gönderir. En az $k$ komşusu vardır. Bir tam eşleşmeyi çıkarıp işlemi tekrarlarız.

**İşaretli maliyet.** Hat toplamları sıfır olan bir tam sayı matrisinde bir hattın mutlak değerler toplamına yük diyelim. Yükler en çok $L$ ise pozitif kısım ile negatif kısmın mutlak değerinin karşılıklı hat toplamları eşittir ve en çok $\lfloor L/2\rfloor$ olur. İkisine aynı tamamlama matrisini ekleyip ayrışımlarını çıkarırız. En çok $L$ terim yeter.

**Temel sınır.** Mod $m$ için en küçük negatif olmayan temsilcilerin hat toplamları birbirine denktir. Eksikleri $m$ ile bölüp doldurarak tüm toplamları $m$ katları ekleyerek en büyüğe tamamlarız. Böylece $B_m(n)\leq (m-1)n$ elde edilir [1].

---

## 3. Etiket çiftlerini yuvarlama

İlk sürümde [6] her kalıntıya ayrı ayrı dengeli kenar renklendirmesi [7] uygulanıyordu. Şimdi tüm etiket sayılarını birlikte kontrol ediyoruz. Eksikleri sonradan doldurabildiğimiz için yalnızca yukarı yönlü sapmaları sınırlamak yeterli.

**Yuvarlama lemması.** $h$ nesnenin her biri için olasılıkları rasyonel olan sonlu sayıda seçenek olsun. Her seçenek sonlu sayıda kısıta toplamı en çok dört olan negatif olmayan rasyonel ağırlıklar yüklesin. Her nesne için tek bir seçenek seçerek her yükü başlangıçtaki beklenen değerinin en çok dört üzerinde tutabiliriz.

**İspat.** Güncel olasılıklardan $x_i>0$ olanların indis kümesi $S$ olsun. İlk yükü $R$, ağırlıkları $w_i$ olan kısıtın eşitliğini yalnızca $\sum_{i\in S}w_i>R+4$ iken koruyalım. Küme küçüldüğü için bıraktığımız kısıt güvenli kalır. Korunan her kısıt için $\sum_{i\in S}w_i(1-x_i)>4$ olur. Bu ifadelerin toplamı şu sayıyı aşmaz.

$$
4\sum_{i\in S}(1-x_i)=4(|S|-h).
$$

$|S|>h$ ise korunan denklem sayısı $|S|-h$ değerinden küçüktür. Nesnelere ait $h$ denklem de eklendiğinde bu sistemin $S$ üzerinde sıfırdan farklı rasyonel bir çekirdek vektörü vardır. Her nesnede toplam sabit olduğundan vektörde iki işaret de bulunur. İlk olasılık sıfıra ulaşıncaya kadar bu yönde ilerleyelim. $S$ küçülür. Boyut $h$ olduğunda her nesneye tek seçenek kalır.

### Düzenli bir çoklu grafa uygulama

$W$ ortak toplamı $D$ olan negatif olmayan bir tam sayı matrisi olsun. $W_{ij}$ sayısı $(i,j)$ hücresindeki kenar sayısını göstersin. $W$ sıfırken sıfır olan mod $b$ bir hedefi kodlayalım. Dolu her hücrede bir kenara hedef değeri, diğerlerine sıfır verelim. Değeri $x$ olan kenara mod $b$ altında $u,x-u$ etiketlerini verelim. Başlangıçta $u$ eşit olasılıklı olsun.

Her hatta her etiketin tekrarlarını da sayalım. Bir seçenek toplam dört katkı verir. Her sayımın beklenen değeri $2D/b$ olur. Lemmaya göre her sayı en çok $p=\lfloor 2D/b\rfloor+4$ olur. Her etiket matrisini $p$ derecesine tamamlayalım. Hat başına toplam ekleme $bp-2D\leq4b$ olur. Sıfır etiketine sıfır katsayısı veren her ağırlıklandırmada tamamlanmış toplam en çok $(b-1)p$ permütasyon gerektirir.

---

## 4. Kalan matris ve basamakları

§3’ü $A$ matrisine mod $m$ altında, her hücrede bir kenarla uygulayalım. Her etiketin katsayısı kendi kalıntısı olsun. Tamamlanan toplam $S$ en çok $(2-2/m)n+4(m-1)$ terim gerektirir. $A-S$ yarı sihirlidir. Ortak toplamı birim matrisle çarpıp bir terim karşılığında çıkaralım. Kalanın hat toplamları sıfırdır. Yalnızca eklenen etiketlerin yerlerinde ve köşegende sıfırdan farklı olabilir. Bu çoklukları $D=4m+1$ ortak toplamına tamamlayıp matrise $W$ diyelim.

**Kaldırma.** Hat toplamları tam sayı olan rasyonel bir matrisi bu toplamları koruyarak aşağı veya yukarı yuvarlayabiliriz. Kesirli hücrelerin iki parçalı grafında derecesi bir olan köşe yoktur. Çift uzunluklu bir çevrimde ilk tam sayı sınırına kadar hücreleri dönüşümlü artırıp azaltırız. Tamamı tam sayı olana dek tekrarlarız. Böylece mod $b$ altında hat toplamları sıfır olan matris, sıfırları korunarak mutlak değerleri $b$ altında ve hat toplamları sıfır olan tam sayılara kaldırılır. Temsilciler matrisi $R$ ise $R/b$ matrisini yuvarlayıp $b$ ile çarpar ve $R$’den çıkarırız. Kalanı mod $m$ için bu şekilde kaldırıp $X$ elde edelim.

### Tek basamağın maliyeti

$b=2s+1$ olsun. Hat toplamları sıfır olan, $W$ üzerinde desteklenen ve $|T_{ij}|\leq b$ koşulunu sağlayan bir tam sayı matrisi $T$ alalım. §3 ile mod $b$ altında kodlayıp etiketlere $-s$ ile $s$ arasındaki tam sayıları verelim. İlk etiketlerin ağırlıklı toplamı $P$, eklemelerinki $E$ olsun. Ağırlıkların toplamı sıfırdır. Bu yüzden $P+E$ matrisinin hat toplamları sıfırdır. Maliyeti en çok $2D+8s$ terimdir. $E$ için her hattın yükü en çok $4bs$ olur.

$T=P+bY$ yazalım. Çokluğu $w>0$ olan hücrede $b|Y_{ij}|\leq b+(b-1)w<b(w+1)$ olduğundan $|Y_{ij}|\leq w$ olur. Diğer hücrelerde elde sıfırdır. Böylece $Y$ için hat yükü en çok $D$ olur. Hat toplamlarını $b$ ile çarpınca $E$’nin karşılık gelen toplamlarını elde ederiz. Dolayısıyla bu toplamların mutlak değeri en çok $e=4s$ olur.

§2 ile biri $e$’den $Y$’nin toplamları çıkarılarak belirlenen, diğeri sabit $e$ toplamlı iki negatif olmayan matris kuralım. Birincisini ekleyip ikincisini çıkaralım. Net değişim $G$ için hat yükü en çok $3e$ olur. $F=Y+G$ ile $-E-bG$ sıfır toplamlıdır. Yükleri en çok $D+12s$ ve $16bs$ olur. $T=(P+E)+bF-E-bG$ içinde ikisine de §2’yi uygulayalım. Ölçekleme ek terim gerektirmez. Toplam maliyet için şu sınırı elde ederiz.

$$
f(D,s)=2D+8s+D+12s+16bs=3D+36s+32s^2.
$$

---

## 5. İki tabanın seçimi

$m\leq12$ için §2’yi doğrudan $X$’e uygulayalım. Hat yükü en çok $(m-1)D$ olur. İlk adım da eklendiğinde $(2-2/m)n$ üzerindeki ek maliyet en çok $4(m-1)+1+(m-1)D\leq52m$ olur.

Aksi halde $bc\geq m-1$ olacak biçimde $b=2s+1$ ve $c=2t+1$ seçelim. §4 ile $X$’i mod $b$ altında $|Z_{ij}|<b$ koşulunu sağlayan $Z$ matrisine kaldıralım. $X=Z+bY$ yazalım. $|X_{ij}|\leq bc$ olduğundan tam sayılarda $|Y_{ij}|\leq c$ olur. Her iki basamak da sıfır toplamlıdır ve $W$’nin desteği dışında sıfırdır. Basamak yöntemini $Z$ ve $Y$ için ayrı ayrı uygulayıp birleşimi mod $m$ altında indirgeyelim. Ek maliyet şu ifadeyi aşmaz.

$$
4(m-1)+1+f(D,s)+f(D,t)=28m+3+36(s+t)+32(s^2+t^2).
$$

| $m$ | $s$ | $t$ | $bc$ |
|---|---|---|---|
| 13–16 | 1 | 2 | 15 |
| 17–26 | 2 | 2 | 25 |
| 27–36 | 2 | 3 | 35 |
| 37–50 | 3 | 3 | 49 |
| 51–64 | 3 | 4 | 63 |

Her aralığın sağ ucunda $bc\geq m-1$ koşulunu, sol ucunda maliyet sınırını denetlemek yeterlidir. $m\geq65$ için $k=\lfloor\sqrt{m-2}\rfloor$ ve $s=t=\lfloor(k+1)/2\rfloor$ alalım. $2s+1\geq k+1$ ve $2s-1\leq k$ olduğu için $bc\geq m-1$ ve $m\geq4s^2-4s+3$ olur. Gerekli eşitsizlik $64s^2+72s+3\leq24m$ biçimindedir. $s\leq4$ için $m\geq65$ yeterlidir. $s\geq5$ için farkın şu pozitif alt sınırı vardır.

$$
32s^2-168s+69=32(s-5)^2+152(s-5)+29>0.
$$

Böylece Teorem 1 kanıtlandı. $n\geq m$ için her iki tarafı $n$ ile bölelim.

$$
-\frac{1-1/m}{n}\leq\frac{B_m(n)}{n}-\left(2-\frac{2}{m}\right)\leq\frac{52m}{n}.
$$

Sabit $m$ için oran $2-2/m$ değerine yaklaşır. $m=o(n)$ olduğunda da fark sıfıra gider. Ayrıca $m\to\infty$ ise oran ikiye yaklaşır. $m^2=o(n)$ durumunda daha hassas açılım $B_m(n)=2n-2n/m+o(n/m)$ olur.

---

## 6. Tek çarpanlarda engel

$m=2h$, $n=ht$ olsun. Gerekirse sıfırlarla tamamlayarak $(2h-1)t$ terimin yettiğini varsayalım. $C_x$ katsayısı $x$ olan terimleri saysın. Sıfırdan farklı sabit $x$ satırı $C_x\geq t$ gerektirir. Eşitlikte her hücreye ya tek bir $x$ ya da toplamı $x$ olan iki katkı gelir. Dolayısıyla $2y=x$ iken $C_y$ çifttir. İlk $n-1$ hücresi $x\neq 0$ olan satırın son hücresindeki toplam katkı sayısına $H$, bunlardan katsayısı $x$ olanlara $H_x$ diyelim. §2’ye göre

$$
H+H_x\leq 2+C_x-t.
$$

**$h=2$ durumu.** $t\geq5$ tek olsun. Üç satır 1, bir satır 3, kalan satırlar son hücresi sıfır olan 2’lerden oluşsun. Mod 4’te tüm toplamlar 2’dir. $C_1,C_3\geq t$ ve $t-2\leq C_2\leq t$ olur. $C_2<t$ ise alt satırların son hücrelerine en çok bir katkı gelir. Hücre sıfır olduğundan bu katkı sıfırdan farklı olamaz. Son sütun için

$$
C_1+C_2+C_3\leq 3(2+C_1-t)+(2+C_3-t).
$$

$C_1\leq2t-C_2$ kullanılırsa $3C_2\leq8$ çıkar. Bu imkânsızdır. Diğer durumda üç sayı da $t$ olur. Alt satırların son hücrelerine 2 katsayısı gelse tek başına kalması gerekirdi. Tek başına 2 hücreyi sıfır yapamaz. Üstteki dört hücrenin her biri en çok bir adet 2 alabilir. Bu, $t$ adet 2 için yetersizdir.

**$h=3$ durumu.** Tek $t\geq3$ için sabit $2,2,4$ satırları, sonu 2 olan bir 5 satırı ve sonu 4 olan 1 satırları alalım. Mod 6’da toplamlar sıfırdır. $4+4=2$ olduğundan $C_2=C_4=t$ çiftlik koşuluyla çelişir. En çok $3t-1=n-1$ tek katsayı vardır. Sabit olmayan her satırın ilk $n-1$ hücresi hepsini kullanır. $C_2,C_4\leq t+1$ olduğundan son sütunun ilk üç hücresinin her biri en çok üç katkı alır. Bunların en çok ikisi tektir. Altı yer $n-1\geq8$ katkıya yetmez.

**$h\geq4$ durumu.** Tek $t\geq3$ için ilk satıra sonu $-(n-1)$ olan 1’ler, ardından $1\leq i\leq n-2$ için sabit $2i$ satırları yazalım. Sütunları sıfıra tamamlayalım. Sıfır dışındaki her çift kalıntı bir sabit satırda geçer. İlk satır, zorunlu $(h-1)t$ çift terime ek olarak en çok bir terime izin verir. $h=4$ iken son hücre de tek olduğundan ek yer yoktur. Çiftlik koşulundan $(2,4)$ ve $(-2,-4)$ çiftlerinin her biri bir ek terim ister. $h\geq5$ için çiftler ayrıktır. $h=4$ için ilk çift yeterlidir.

---

## 7. Çift çarpanlar ve kesin örnekler

$t=2k$, $k\geq3h+2$ olsun. $a=h$, $m=2h$, $n=mk$ ve $S=R\setminus\{0,a\}$ alalım. Etiketi $x$ olan satır ilk $n-1$ hücrede $x$, sonda $x+a$ içerir. $S$’nin her etiketini bir kez kullanalım. Ardından $1,h-1$ ve son olarak $n-m$ adet $a$ ekleyelim. $S$’nin elemanları zıt çiftler halinde sıfıra, ek çift ise $a$’ya toplanır. $n-m$ ve $n$ çift olduğundan her hat toplamı $a$ olur.

$r=(m-1)t$ terim varsayalım. $x\in S$ için $a$ katsayılı katkıları saymadan diğerlerine birer puan, $x$ veya $x+a$ katsayılılara birer ek puan verelim. $x$ satırının her hücresi iki puan gerektirir. Yalnız $a$ katsayılarının toplamı sıfır veya $a$ olur. Başka tek bir katkı varsa katsayısı $x$ veya $x+a$ olmak zorundadır. Dolayısıyla

$$
r-C_a+C_x+C_{x+a}\geq2n.
$$

Ayrık $h-1$ tane $\{x,x+a\}$ çifti için birer kez toplayalım. Toplam sayıları en çok $r-C_a$ olduğundan $C_a\leq t$ elde ederiz. $a$ etiketli satırlardan $C_a\geq t-2$ çıkar. Son hücreleri sıfırdır ve $H+H_a\leq2$ nedeniyle bu hücrelere $a$ gelemez.

$x\in S$ iken son hücrede en az bir katkı $a$’dan farklıdır. Demek ki buraya en çok $D_x=C_x+1-t$ adet $a$ gelir ve $D_x\geq0$ olur. Toplarsak

$$
\sum_{x\in S}D_x\leq r-C_a+(m-2)(1-t)\leq m.
$$

Ek satırların her biri de en çok $m$ adet alır. Son sütunda en fazla $3m$ adet $a$ bulunabilir. Oysa $C_a\geq t-2>3m$ olur. Bu çelişki ve §6, Teorem 2’yi kanıtlar.

### §6’daki dört matris

| $m$ | $n$ | $(2-2/m)n$ | $\beta_m(A)$ |
|---|---|---|---|
| 4 | 10 | 15 | 16 |
| 4 | 14 | 21 | 22 |
| 6 | 9 | 15 | 16 |
| 6 | 15 | 25 | 26 |

Açık permütasyon listeleri bu uzunluklara ulaşır. Her değer ilgili matris için kesindir ve $B_m(n)$ için bir alt sınır verir.

---

## 8. Kapsam ve doğrulama

**Mod 3.** Önceki mod 3 ispatımız her pozitif boyutta $B_3(n)\leq\lceil 3n/2\rceil$ verir. Bakhodirkhodzhaev [8], $n\geq6$ için $B_3(n)=\lceil4n/3\rceil$ sonucunu bildirir. Teorem 2 bu yuvarlama düzeninin tüm çift modlara genellenemeyeceğini gösterir. İki teoremin de ispatı bu mod 3 sonucundan bağımsızdır.

**Biçimsel kapsam.** uniform alt projesinde Lean 4.19.0 ve Mathlib v4.19.0 üst sınırı (UniformSM), alt sınırı ve çift mod farkını (LowerSM), değişen mod tahminlerini (MovingSM) denetler. Limitler, her pozitif tam sayı hassasiyet parametresi için yeterince büyük boyutlarda geçerli, paydaları temizlenmiş eşitsizliklerle yazılmıştır. Özgün ispat, sabit mod limitini gerçek sayılarda ifade eder.

**Kayıtlar.** Temiz derleme günlüğünde 14 modül ve 20 aksiyom sorgusu bulunur. Yalnızca propext, Classical.choice ve Quot.sound görünür. Dört kesin uzunluğu ayrı bir Lean dosyası (Examples) denetler. Bağımsız genişlik öncelikli arama 19 parametre çiftinde 72.571 matrisi taradı. İspatlar deneylere dayanmaz. İlk sürüm [6] dengeli renklendirme ispatını ve diğer kesin durumları içerir.

**Açıklama.** Araştırma, biçimsel ispat, hesaplama ve yazımda ChatGPT, Codex ve Claude kullanıldı. Ön baskı için öncelik veya bağımsız hakem onayı iddiası yoktur.

### Kaynaklar

[1] D. B. Leep and G. Myerson. [Marriage, Magic, and Solitaire](https://doi.org/10.2307/2589146). American Mathematical Monthly 106 (1999), 419–429. See §9.

[2] G. Myerson. [Open problems which might benefit from computational experiments](https://mathoverflow.net/a/499014). MathOverflow, answer 499014, item 3 (2025).

[3] R. A. Brualdi and S. A. Meyer. [Combinatorial properties of integer matrices and integer matrices mod k](https://doi.org/10.1080/03081087.2017.1356260). Linear and Multilinear Algebra 66 (2018), 1380–1402.

[4] R. A. Brualdi and S. A. Meyer. [Corrigendum to item 3](https://doi.org/10.1080/03081087.2018.1538314). Linear and Multilinear Algebra 67 (2019), 647–648.

[5] P. Hall. [On Representatives of Subsets](https://doi.org/10.1112/jlms/s1-10.37.26). Journal of the London Mathematical Society 10 (1935), 26–30.

[6] M. Öztürk. [Permutation length of semimagic matrices modulo m](https://github.com/MstfOztrk/semimagic-permutation-length/tree/a954850fea6d870bb708b9d26279303ad5613295/paper). First version, 6 December 2026.

[7] D. de Werra. [Equitable colorations of graphs](https://www.numdam.org/item/M2AN_1971__5_3_3_0/). R.I.R.O. Série rouge 5 (1971), 3–8.

[8] T. Bakhodirkhodzhaev. [Ternary permutation support, Theorem 1](https://zenodo.org/records/25262539). Zenodo, record 25262539.
