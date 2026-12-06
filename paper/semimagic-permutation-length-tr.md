# Modüler yarı sihirli matrislerin permütasyon uzunluğu

AUTHOR: Mustafa Öztürk
DATE: 6 Aralık 2026 • Ön baskı

## Özet

βₘ(A), ℤ/mℤ üzerindeki n × n boyutlu bir A matrisini toplam olarak veren katsayılı permütasyon matrislerinin en az sayısı olsun. Bₘ(n) ile ortak satır ve sütun toplamına sahip matrisler üzerindeki en büyük βₘ(A) değerini gösterelim. Her sabit m ≥ 2 tamsayısı için Bₘ(n) = (2 − 2/m)n + Oₘ(1) olduğunu kanıtlıyoruz. Alt sınır, seçili satırlarda sabit parçalar içeren bir matris ailesinde, tek bir permütasyonun isabet ettiği hücreleri katsayılarına göre saymaktan gelir. Üst sınır için, dengeli kenar renklendirmesi yardımıyla her girdi iki kalana ayrılır ve katsayı adetleri yaklaşık olarak eşitlenir. Düzenli tamamlama ve modüler düzeltme, bu ayrımı bir permütasyon ayrıştırmasına dönüştürür. Sabit modül limiti Lean 4’te biçimselleştirildi ve ayrı bir yerel Windows derlemesinde de doğrulandı.

**Anahtar kelimeler.** Yarı sihirli matrisler, permütasyon matrisleri, dengeli kenar renklendirmesi, modüler doğrusal birleşimler, biçimsel doğrulama.

## 1. Giriş ve ana sonuç

m ≥ 2 için R = ℤ/mℤ olsun. π ∈ Sₙ için P_π, π(i) = j olduğunda (i,j) girdisi 1, diğer durumlarda 0 olan permütasyon matrisidir. Bütün satır ve sütun toplamları ortak bir d ∈ R değerine eşitse A ∈ Rⁿˣⁿ matrisine yarı sihirli diyelim. A = ∑_{t=1}ʳ c_t P_{π_t}, c_t ∈ R gösterimindeki en küçük r değerini βₘ(A) ile gösterelim. Bₘ(n), yarı sihirli matrisler üzerindeki en büyük βₘ(A) değeridir. Sıfır katsayılar atılabilir ve yinelenen permütasyonlar birleştirilebilir. Bu nedenle sıfır katsayılara ve tekrarlara izin vermek, sıfır dışı katsayılı farklı permütasyonları saymakla aynı minimumu verir.

Leep ve Myerson yarı sihirli matrislerin permütasyon ayrıştırmalarını inceledi [1]. Myerson daha sonra B₃(n) ≤ ⌈3n/2⌉ eşitsizliğinin geçerli olup olmadığını sordu [2]. Brualdi ve Meyer, ℤ ve ℤ/mℤ üzerinde ilgili üreteç kümelerini ve ayrıştırma problemlerini ele aldı [3, 4]. Depodaki mod 3 çalışması n = 3k, 3k+1 ve 3k+2 için sırasıyla 4k+1, 4k+3 ve 4k+4 üst sınırlarını, ayrıca bütün n ≥ 1 için Myerson’ın sınırını verir [6].

**Teorem 1.** m ≥ 2 ve n ≥ 1 için p = 2⌊n/m⌋ + 2m ve D = 4m(m−1)² olsun. O hâlde Bₘ(n) ≤ (m−1)p + D. n ≥ m için

> Bₘ(n) ≥ ⌈2(m−1)(n−1)/m⌉.

Ayrıca m, n’yi bölüyorsa n−1 yerine n kullanılabilir. Dolayısıyla her sabit m ≥ 2 için

> lim_{n→∞} Bₘ(n)/n = 2 − 2/m.

Sonuç hem asal hem bileşik modülleri kapsar. Üst sınırdaki toplamsal sabit m’ye bağlıdır ve limitte m sabit tutulur. Aşağıdaki kanıt, ayrıştırmayı oluşturmak için sonlu bir algoritma da verir.

## 2. Tamsayı tamamlama ve modüler kaldırma

**Lemma 2 (taşıma ve düzenli ayrıştırma).** Negatif olmayan tamsayı satır ve sütun kotalarının toplamları eşitse bu kotaları gerçekleştiren negatif olmayan bir tamsayı matrisi vardır. Her satır ve sütun toplamı k olan negatif olmayan bir kare tamsayı matrisi, k permütasyon matrisinin toplamıdır.

**Kanıt.** Ortak toplam pozitifse kalan kotaları pozitif olan bir satır ve sütun seçip ilgili hücreye bu iki kotanın küçüğünü ekleyelim. Bu işlem kalan toplamı azaltır ve iki kota toplamını eşit tutar. İşlem sonlu sayıda adımda biter. Düzenli ayrıştırmada k = 0 ise matris sıfırdır. k > 0 ise bir X satır kümesindeki k|X| birim, pozitif girdiler üzerinden komşu olan N(X) sütunlarına dağılır. Bu sütunlar en çok k|N(X)| birim alabildiği için Hall teoremi [7] destek üzerinde bir tam eşleme verir. Eşlemenin permütasyon matrisini çıkarıp k−1 derecesinde tümevarım uygulayalım. □

**Lemma 3 (modüler kaldırma).** Yarı sihirli bir E matrisinin en küçük negatif olmayan temsilcilerinden oluşan tamsayı matrisinin her satır ve sütun toplamı en çok D ise βₘ(E) ≤ D.

**Kanıt.** R_E temsilci matrisi, K ise en büyük satır veya sütun toplamı olsun. Her toplam, E’nin ortak toplamına mod m denktir. Dolayısıyla K’ya olan her açık, m’nin negatif olmayan bir katıdır. Satır ve sütun açıklarının toplamları eşittir. Açıkları m’ye bölelim, Lemma 2 ile bir taşıma matrisi bulalım ve bunun m katını R_E’ye ekleyelim. Böylece E’ye mod m denk, K-düzenli bir matris elde edilir. Lemma 2 bu matrisi K ≤ D permütasyona ayırır. □

Lemma 3 doğrudan A’ya uygulandığında βₘ(A) ≤ (m−1)n elde edilir. Ayrıca, sol üst (n−1) × (n−1) blok ve ortak toplam A’yı tek biçimde belirler. Son sütunla son satır çıkarma yoluyla doldurulur. Tüm satır toplamları ile tüm sütun toplamlarının toplamları eşit olduğundan sağ alt girdi için iki koşul uyuşur. Dolayısıyla yarı sihirli matrislerin sayısı m^((n−1)²+1) olur.

## 3. Tek isabetleri sayarak alt sınır

n ≥ m olsun. Her a = 1,…,m−1 için a’ncı satırın ilk n−1 hücresine a kalanını yazalım. Sol üst blokta geriye kalan girdiler sıfır olsun. Önceki bölümdeki yöntemle bu bloğu ortak toplamı sıfır olan bir matrise genişletelim. Seçili m−1 satırın her birinde, o satıra ayrılan sıfır dışı kalana eşit q = n−1 hücre bulunur.

r katsayılı permütasyon içeren bir gösterim alalım. Her seçili hücreye en az bir permütasyon isabet eder. Yalnız bir permütasyon isabet ediyorsa onun katsayısı hücrenin a değerine eşit olmalıdır. a’ncı satırdaki seçili j hücresi için isabet sayısı h_j, h_j = 1 olayının göstergesi s_j olsun. O zaman h_j+s_j ≥ 2. Bir permütasyon bir satırda en çok bir seçili hücreye isabet ettiğinden ∑ h_j ≤ r. Benzer biçimde ∑ s_j ≤ r_a olur. Burada r_a, katsayısı a olan terimlerin sayısıdır. Böylece 2q ≤ r+r_a elde edilir. m−1 farklı sıfır dışı katsayı üzerinden toplar ve ∑ r_a ≤ r kullanırsak mr ≥ 2(m−1)q çıkar.

m, n’yi bölüyorsa, 1,…,m−1 değerlerini taşıyan m−1 tam sabit satır kullanalım. Bir ek satırın sabit değerini −∑_{a=1}^{m−1} a seçip kalan satırları sıfırla dolduralım. Her sütunun toplamı sıfırdır. m, n’yi böldüğünden her satırın toplamı da sıfırdır. Bu tanık için q = n olur.

## 4. Dengeli kenar renklendirmesiyle üst sınır

**Lemma 4 (dengeli iki parçalı çizge renklendirmesi [5]).** Sonlu bir iki parçalı çizgenin kenarları m ≥ 1 renge boyanabilir ve d dereceli her köşede her renk ⌊d/m⌋ veya ⌈d/m⌉ kez görülür.

**Kanıt.** Her köşedeki kenarları m boyutlu gruplara ve varsa daha küçük bir son gruba ayıralım. Köşeyi grup başına bir kopyayla değiştirelim. Her eski kenarı, iki ucunda kendisine ayrılmış kopyalar arasına koyalım. İki taraftaki köşe sayılarını, gerekirse yalıtılmış köşeler ekleyerek eşitleyelim. Yeni çizgenin en büyük derecesi m’dir ve iki taraftaki toplam derece açıkları eşittir. Lemma 2 ile kenar ekleyip m-düzenli bir çoklu çizge elde edelim ve onu m tam eşlemeye ayıralım. Her eşlemeye farklı bir renk verip eklenen kenarları kaldıralım. Tam gruplar her renkten bir kenar, eksik grup ise her renkten en çok bir kenar içerir. Kopyaları birleştirince istenen renk adetleri elde edilir. □

**Adım 1. Girdileri iki parçaya ayırma.** Her s ∈ R için satır ve sütunları köşe, değeri s olan hücreleri kenar olarak alıp Lemma 4’ü uygulayalım. Renkleri R ile etiketleyelim. Değeri s ve rengi b olan (i,j) hücresine (b,s−b) sıralı ikilisini atayalım. Sıfır dışı her a ∈ R için W_a(i,j), bu ikilide a’nın kaç kez göründüğünü saysın. İki bileşen de a ise adet ikidir. R üzerinde hücre hücre A = ∑_{a≠0} aW_a elde edilir.

**Adım 2. Satır ve sütun toplamlarının denetimi.** Bir v satırı veya sütunu seçelim. d_s, burada s değerli girdi sayısı ve Q = ∑_s ⌊d_s/m⌋ olsun. ∑_s d_s = n ve ∑_s (d_s mod m) ≤ m(m−1) olduğundan

> ⌊n/m⌋ − (m−1) ≤ Q ≤ ⌊n/m⌋.

Değeri s olan hücrelerde a, ilk konumda a renginden ve ikinci konumda s−a renginden gelir. İki renk çakışsa da iki konum ayrı sayılır. Lemma 4’e göre iki adet toplamı 2⌊d_s/m⌋ ile 2⌊d_s/m⌋+2 arasındadır. Dolayısıyla W_a’nın her satır ve sütun toplamı 2⌊n/m⌋−2(m−1) ile p = 2⌊n/m⌋+2m arasındadır. Bu eşitsizlikler tamsayılardadır ve alt sınır negatif olduğunda bir kısıt getirmez.

**Adım 3. Tamamlama ve ayrıştırma.** Her a ≠ 0 için W_a’nın p’ye olan satır ve sütun açıkları negatif değildir, toplamları eşittir ve her açık en çok 4m’dir. Lemma 2 ile bir Z_a taşıma matrisi bulup W_a+Z_a’yı p permütasyona ayıralım. R üzerinde S = ∑_{a≠0} a(W_a+Z_a) olsun. Böylece S, en çok (m−1)p katsayılı permütasyona ayrılır ve yarı sihirlidir.

**Adım 4. Hatayı düzeltme.** E = A−S = −∑_{a≠0} aZ_a da yarı sihirlidir. Bir satır veya sütunda E’nin sıfır dışı her hücresi en az bir Z_a’nın desteğindedir. Z_a’ların o satır veya sütundaki toplamı en çok 4m(m−1) olduğundan E’nin sıfır dışı hücre sayısı da bu miktarı aşamaz. Her temsilci en çok m−1 olduğundan temsilci toplamı en çok D = 4m(m−1)² olur. Lemma 3, E’yi en çok D permütasyona ayırır. S ve E ayrıştırmalarını birleştirmek Teorem 1’in üst sınırını verir. Alt ve üst sınırları n’ye bölüp n’yi sonsuza götürmek limiti kanıtlar. □

## 5. Ek sınırlar ve kesin değerler

**Seyrek yuvarlama yöntemi.** Aynı katsayı ayrımı 2(m−1)n/m + 8(m−1) + 16(m−1)² üst sınırını da verir. (b,Aᵢⱼ−b) ikilisi için başlangıçta 1/m değerli x_{ij,b} değişkeni koyalım. Her hücrede toplam 1 olsun. Her satır veya sütunda, sıfır dışı her katsayının ağırlıklı adedi başlangıçta 2n/m olarak korunsun. İki bileşenin her biri bir satır ve bir sütuna katkı yaptığından bir değişkenin bu adet denklemlerindeki toplam ağırlığı en çok dörttür. 0 veya 1’e ulaşan değişkenleri sabitleyelim. Kesirli değişkenler üzerindeki kalan ağırlığı en çok sekiz olan adet denklemlerini kalıcı olarak bırakalım. F değişken kesirliyse bunlara temas eden hücre denklemleri en çok F/2 tanedir. Etkin adet denklemleri F/2’den azdır, çünkü her birinin ağırlığı sekizden büyük ve toplam ağırlık en çok 4F’dir. F > 0 olduğunda korunan denklemlerin sıfır uzayında bir değişken 0 veya 1’e varana kadar ilerleyelim. Son adetler 2n/m’den en çok sekiz sapar. Her katsayı için en büyük satır veya sütun toplamına tamamlandığında en büyük açık 16’dır. Hataya Lemma 3 uygulanınca belirtilen sınır elde edilir. Bu toplamsal sabit, Teorem 1’de p yerine 2n/m+2m konduğunda elde edilen sabitten m ≥ 5 için küçüktür.

**Büyüyen m için bir sınır.** m−1 ≤ 2ᵏ ve k ≥ 0 ise Bₘ(n) ≤ 2⌊n/2⌋(k+1)+1. Tamsayı satır ve sütun toplamlarına sahip bir rasyonel matris, bu toplamlar korunarak hücre hücre aşağıya veya yukarıya yuvarlanabilir. Önce taban değerleri çıkaralım. Kesirli konumlarda birim kapasiteli satır-sütun akışı ve tamsayı kotalar, tamsayı maksimum akış yoluyla böyle bir yuvarlama verir. A’dan dI çıkaralım, en küçük negatif olmayan temsilciler matrisi R’yi alalım ve R/m’yi ortak tamsayı toplamlarını koruyarak H’ye yuvarlayalım. R−mH, satır ve sütun toplamları sıfır, mutlak girdileri en çok m−1 olan bir kaldırmadır. Mutlak girdileri en çok 2ᵏ olan sıfır toplamlı bir X için k>0 iken X/2’yi, satır ve sütun toplamları sıfır kalacak şekilde Y’ye yuvarlayalım. Y’nin mutlak girdileri en çok 2^(k−1) olur ve X−2Y, {−1,0,1} girdili sıfır toplamlı bir matristir. k=0 iken doğrudan X kullanılır. Bu işaretli matrisin pozitif ve negatif kısımları her satır ve sütunda eşit ve en çok ⌊n/2⌋ toplamına sahiptir. İki kısma aynı taşıma matrisini ekleyerek ortak derece ⌊n/2⌋’ye tamamlayıp ayrıştırmalarını çıkaralım. Her adım en çok 2⌊n/2⌋ permütasyon gerektirir. k+1 adım sonunda dI’yı geri eklemek sınırı verir.

**Küçük boyutlar.** Bₘ(1)=1 ve Bₘ(2)=2. Her 2 × 2 yarı sihirli matris iki permütasyon matrisinin birleşimidir ve tüm girdileri 1 olan matris her ikisini de gerektirir. Benzer biçimde temel üst sınır ve tüm girdileri 1 olan matris B₂(n)=n sonucunu verir. n=3 için

> Bₘ(3) = 6 − ⌈6/m⌉.

Her hücre tam bir çift ve bir tek permütasyona aittir. Her çift-tek permütasyon çifti de tek bir hücrede kesişir. Bu nedenle, katsayıları matrise gönderen dönüşümün çekirdeği, üç çift katsayıya ortak t ekleyip üç tek katsayıdan t çıkarmaktan ibarettir. Çekirdeğin boyutu m, görüntünün boyutu m⁵’tir. Görüntü böylece bütün 3 × 3 yarı sihirli matrisleri kapsar. Bir eşsınıfta altı katsayının her biri t’nin tam bir değeri için sıfırlanır. En iyi seçim, sıfırlayan değerler arasında en sık görüleni seçer. En büyük tekrar en az ⌈6/m⌉’dir ve altı değer m kalana olabildiğince dengeli dağıtıldığında eşitlik elde edilir.

**Sabit n, büyük m.** d=(n−1)²+1 olsun. Birim permütasyon, (i n) yer değiştirmeleri ve farklı i,j<n için (i j n) döngüleri, R üzerindeki yarı sihirli matrisleri geren d permütasyon matrisi verir. Sol üst blokta (i n)’den birim permütasyon matrisini çıkarmak, ortak toplamı sıfır olan −Eᵢᵢ’yi verir. Benzer fark (i j n) için Eᵢⱼ−Eᵢᵢ−Eⱼⱼ olur. Burada P_π(i,π(i))=1 kullanılır. Bu farklar ortak toplam sıfırken bütün sol üst bloğu, birim matris ise ortak toplamı bağımsız olarak belirler. C binom katsayısı olmak üzere m > C(n!,d−1) ise, d−1 veya daha az terimle temsil edilebilen en çok C(n!,d−1)m^(d−1) matris vardır. Çünkü her destek d−1 elemana tamamlanabilir ve tüm destekler üzerinden birleşim sınırı uygulanabilir. Bu sayı mᵈ’den küçüktür. Dolayısıyla bu aralıkta Bₘ(n)=d olur.

## 6. Hesaplama ve biçimsel doğrulama

n≤4 ve 2≤m≤5 için yapılan kapsamlı genişlik öncelikli aramada bir durumun koordinatları sol üst blok ile ortak toplamdır. Her kenar bir permütasyon matrisinin sıfır dışı katsayılı katını ekler. Dolayısıyla sıfırdan olan uzaklık tam olarak βₘ, en büyük uzaklık Bₘ(n)’dir. n=4 için m=2,3,4,5 sırasına karşılık gelen maksimumlar 4,6,6,7’dir. Dördüncü boyutta mod 3 değeri daha önce biliniyordu [1]. Ayrıca yapıcı bir Python uygulaması ve kaydedilmiş 108 sertifika kontrolü mevcuttur. Bu deneyler limit kanıtının dışında tutulur.

Lean’de `SemimagicAsymptotic.main`, her 2≤m doğal sayısı için limiti ifade eder ve iki sınırı kendi kanıtında çıkarır. Özgün kaynak Lean 4.37.0-rc2 ve Mathlib ile denetlendi. Biçimsel üst sınır mr ≤ 2(m−1)n+10m⁵ biçimindedir. Lemma 3’e göre daha geniş bir modüler kaldırma sınırı kullanır. Ayrıca bir uyumluluk kopyası yerel Windows Lean 4.19.0 yürütülebilir dosyası ve c44e0c8ee63ca166450922a373c7409c5d26b00b Mathlib sürümüyle yeniden derlendi. Derleme ve ayrı teorem imzası denetiminin ikisi de sıfır çıkış koduyla sonuçlandı ve uyarılar hata olarak ele alındı. Her iki aksiyom raporu da propext, Classical.choice ve Quot.sound bildirdi. Biçimsel kapsam genel alt sınır, limit için yeterli bir genel üst sınır ve limitin kendisidir. Bölüm 5’teki diğer sonuçlar bu metinde matematiksel olarak kanıtlanmıştır. Kaynak özetleri, uyumluluk değişiklikleri ve derleme günlüğü depodadır [6].

**Araştırma durumu ve açıklama.** Bu metin bir ön baskıdır. Kaynaklar problemin ve kullanılan yardımcı sonuçların geçmişini belgeler. Sabit modüldeki asimptotik formülün yayın önceliği henüz belirlenmedi. Matematiksel keşif, biçimselleştirme, hesaplama ve metin hazırlamada ChatGPT, Codex ve Claude desteği kullanıldı.

## Kaynakça

[1] D. B. Leep ve G. Myerson, “Marriage, Magic, and Solitaire,” American Mathematical Monthly 106 (1999), no. 5, 419–429, özellikle §9. https://doi.org/10.2307/2589146

[2] G. Myerson, “Open problems which might benefit from computational experiments” başlıklı soruya yanıt, MathOverflow, 11 Ağustos 2025, üçüncü soru. https://mathoverflow.net/a/499014

[3] R. A. Brualdi ve S. A. Meyer, “Combinatorial properties of integer matrices and integer matrices mod k,” Linear and Multilinear Algebra 66 (2018), no. 7, 1380–1402. https://doi.org/10.1080/03081087.2017.1356260

[4] R. A. Brualdi ve S. A. Meyer, [3] için düzeltme, Linear and Multilinear Algebra 67 (2019), no. 3, 647–648. https://doi.org/10.1080/03081087.2018.1538314

[5] D. de Werra, “Equitable colorations of graphs,” R.I.R.O. Recherche opérationnelle, Série rouge 5 (1971), no. R3, 3–8, Sonuç 3. https://www.numdam.org/item/M2AN_1971__5_3_3_0/

[6] M. Öztürk, kaynak kodu, kanıt notları ve doğrulama çıktıları. https://github.com/MstfOztrk/semimagic-permutation-length

[7] P. Hall, “On Representatives of Subsets,” Journal of the London Mathematical Society s1-10 (1935), no. 1, 26–30. https://doi.org/10.1112/jlms/s1-10.37.26
