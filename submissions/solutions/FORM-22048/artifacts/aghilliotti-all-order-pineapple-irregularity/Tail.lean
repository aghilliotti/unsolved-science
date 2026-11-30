import Mathlib.Tactic

namespace Pineapple
noncomputable section

def normMargin (b s d gap eta : ℝ) : ℝ :=
  d^2+s*d+gap/2+eta-(d+1)*((b-s-1)/(b+s+d+1))

def Special (s B : ℝ) : Prop :=
  (s = -1 ∧ B=2) ∨ (s=0 ∧ B=0) ∨ (s=1 ∧ B=0) ∨
  (s=-(1/2) ∧ B=1) ∨ (s=1/2 ∧ B=0)

private theorem quadratic_lower (s B d : ℝ) (h : Special s B) (_hd : 0 ≤ d) :
    -1/4 ≤ d^2+(s-1)*d+B/2 := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    nlinarith [sq_nonneg (d-1), sq_nonneg (d-1/2), sq_nonneg (d-3/4),
      sq_nonneg (d-1/4), sq_nonneg d]

private theorem quadratic_above_one (s B d : ℝ) (h : Special s B) (hd : 1 ≤ d) :
    (d-1)^2 ≤ d^2+(s-1)*d+B/2 := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    nlinarith

private theorem ratio_le_one {b s d : ℝ} (hb : 128 ≤ b) (hs : -1 ≤ s) (hd : 0 ≤ d) :
    (b-s-1)/(b+s+d+1) ≤ 1 := by
  apply (div_le_iff₀ (by linarith : 0 < b+s+d+1)).2
  linarith

theorem upper_clique_margin {b s d gap eta : ℝ} (hb : 128 ≤ b) (hs : 3/2 ≤ s)
    (hd : 0 ≤ d) (hB : s*(s-1) ≤ gap) (hEta : 31/32 ≤ eta) :
    0 < normMargin b s d gap eta := by
  have hr := ratio_le_one hb (by linarith : -1 ≤ s) hd
  have hterm := mul_le_mul_of_nonneg_left hr (by linarith : 0≤d+1)
  have hprod := mul_nonneg (by linarith : 0≤s-3/2) (by linarith : 0≤s+1/2)
  have hnon := mul_nonneg (by linarith : 0≤s-1) hd
  unfold normMargin
  nlinarith [sq_nonneg d]

theorem near_lower_clique_margin {b h d gap eta : ℝ} (hb : 128 ≤ b)
    (hh : 3/2 ≤ h) (hhb : h ≤ b/2) (hd : 0 ≤ d)
    (hB : h^2+h ≤ gap) (hEta : 31/32 ≤ eta) :
    0 < normMargin b (-h) d gap eta := by
  have den : 64 ≤ b-h+d+1 := by linarith
  have hr : (b+h-1)/(b-h+d+1) ≤ 1+(h-1)/32 := by
    apply (div_le_iff₀ (by linarith : 0<b-h+d+1)).2
    have hprod := mul_nonneg (by linarith : 0≤h-1)
      (by linarith : 0≤b-h+d+1-64)
    nlinarith
  have hterm := mul_le_mul_of_nonneg_left hr (by linarith : 0≤d+1)
  have hsq := sq_nonneg (d-(h+1+(h-1)/32)/2)
  unfold normMargin
  have h₁ : (b - -h - 1) / (b + -h + d + 1) ≤ 1 + (h - 1) / 32 := by
    simpa [sub_eq_add_neg] using hr
  have h₁' := mul_le_mul_of_nonneg_left h₁ (by linarith : 0≤d+1)
  nlinarith [sq_nonneg (h-3/2)]

theorem far_lower_clique_margin {b h d gap eta : ℝ} (hb : 128 ≤ b)
    (hh : b/2 ≤ h) (hbound : h ≤ b-1) (hd : 0 ≤ d)
    (hstep : h^2 ≤ 2*b*d) (hB : h^2+h ≤ gap) (hEta : 31/32 ≤ eta) :
    0 < normMargin b (-h) d gap eta := by
  have hpos : 0<b := by linarith
  have hbmul : 0 ≤ b*(2*(b-h+d)-b) := by nlinarith [sq_nonneg (b-h)]
  have hden : b/2+1 ≤ b-h+d+1 := by
    have hnon := nonneg_of_mul_nonneg_right hbmul hpos
    linarith
  have hr : (b - -h - 1) / (b + -h + d + 1) ≤ 4 := by
    apply (div_le_iff₀ (by linarith : 0<b+-h+d+1)).2
    linarith
  have hterm := mul_le_mul_of_nonneg_left hr (by linarith : 0≤d+1)
  have hc : 64 ≤ h := by linarith
  unfold normMargin
  nlinarith [sq_nonneg (d-(h+4)/2), sq_nonneg (h-64)]

theorem intermediate_degree_margin {b s d B eta E : ℝ} (hb : 128 ≤ b)
    (hs : Special s B) (hd : 0 ≤ d) (hEta : 31/32 ≤ eta) (hE : b-3 ≤ E) :
    0 < normMargin b s d B eta + E/(b+s+d+1) := by
  have ⟨hslo,hshi,hB⟩ : -1 ≤ s ∧ s ≤ 1 ∧ 0 ≤ B := by
    rcases hs with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      norm_num
  have hr := ratio_le_one hb hslo hd
  have hterm := mul_le_mul_of_nonneg_left hr (by linarith : 0≤d+1)
  have hpos : 0 < b+s+d+1 := by linarith
  have hEnon : 0≤E/(b+s+d+1) := div_nonneg (by linarith) hpos.le
  by_cases hp : 0 < normMargin b s d B eta
  · linarith
  have hlow : -9/32 ≤ normMargin b s d B eta := by
    have hq := quadratic_lower s B d hs hd
    unfold normMargin
    linarith
  have hds : d < 3 := by
    by_contra! hh
    have hpos2 := mul_nonneg (by linarith : 0≤d-3) (by linarith : 0≤d+1)
    have hpos3 := mul_nonneg (by linarith : 0≤s+1) hd
    unfold normMargin at hp
    nlinarith
  have hg : 9/32 < E/(b+s+d+1) := by
    apply (lt_div_iff₀ hpos).2
    linarith
  linarith

theorem multiple_high_degree_margin {b s d B eta : ℝ} (hb : 128 ≤ b)
    (hs : Special s B) (hd : 63/32 ≤ d) (hEta : 31/32 ≤ eta) :
    0 < normMargin b s d B eta := by
  have hslo : -1 ≤ s := by
    rcases hs with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      norm_num
  have hr := ratio_le_one hb hslo (by linarith : 0 ≤ d)
  have hterm := mul_le_mul_of_nonneg_left hr (by linarith : 0≤d+1)
  have hq := quadratic_above_one s B d hs (by linarith)
  unfold normMargin
  nlinarith [sq_nonneg (d-63/32)]

def tailA (n a0 : ℝ) : ℝ := (n*a0+4)*(n*(a0+1)+4)-(n-a0-1)*n^2
def tailD (n a0 : ℝ) : ℝ := n*tailA n a0
def tailF (n a0 a t : ℝ) : ℝ :=
  (n-a0-1)*n^3+((a-a0)*(a+a0-n-1)+2*t)*tailA n a0

def tailNumerator (n a0 a t : ℝ) : ℝ :=
  let D := tailD n a0
  let F := tailF n a0 a t
  ((a*D+F)*F-t*D^2)*((a+1)*D+F)-(n-a-1)*(D+F)*D^2

theorem cleared_trace_margin {n a0 a t : ℝ}
    (hD : 0 < tailD n a0) (hF : 0 ≤ tailF n a0 a t) (ha : 0 ≤ a)
    (hp : 0 < tailNumerator n a0 a t) :
    let d := tailF n a0 a t / tailD n a0
    0 < (a+d)*d-t-(n-a-1)*(d+1)/(a+d+1) := by
  dsimp only
  let D := tailD n a0
  let F := tailF n a0 a t
  change 0 < D at hD
  change 0 ≤ F at hF
  change 0 < ((a*D+F)*F-t*D^2)*((a+1)*D+F)-(n-a-1)*(D+F)*D^2 at hp
  change 0 < (a+F/D)*(F/D)-t-(n-a-1)*(F/D+1)/(a+F/D+1)
  have hE : 0 < (a+1)*D+F := by positivity
  have hG : 0 < a+F/D+1 := by positivity
  have hx : D^2*((a+1)*D+F)*((a+F/D)*(F/D)-t-(n-a-1)*(F/D+1)/(a+F/D+1)) =
      ((a*D+F)*F-t*D^2)*((a+1)*D+F)-(n-a-1)*(D+F)*D^2 := by
    field_simp [hD.ne', hE.ne', hG.ne'] <;> ring
  apply pos_of_mul_pos_right ?_ (show 0 ≤ D^2*((a+1)*D+F) by positivity)
  rwa [hx]

theorem rational_denominator_positive {n a0 : ℝ} (hn : 256 ≤ n)
    (ha0 : n/2 ≤ a0) : 0 < tailD n a0 := by
  have hnp : 0<n := by linarith
  have hap : 0<a0 := by linarith
  have hE : 0 < a0*(a0+1)-(n-a0-1) := by nlinarith [sq_nonneg (a0-1)]
  unfold tailD tailA
  apply mul_pos hnp
  have hmul := mul_pos hE (sq_pos_of_pos hnp)
  nlinarith [mul_nonneg hnp.le hap.le]

theorem num_p0_m1_y0 (z : ℝ) (hz : 0 ≤ z) :
    0 < tailNumerator (2*(z+128)+0) (z+128+0) (z+128+(-1)) (0*(z+128+(-1)-1)) := by
  unfold tailNumerator tailD tailF tailA
  calc
    0 < 2557770232788868924411890830944534528
      + 320483852686909606615988959082201088 * z^1
      + 18823215507099836199141482597875712 * z^2
      + 687905460349341978587874996506624 * z^3
      + 17508222135380612263730665127936 * z^4
      + 329067502658081469280127718400 * z^5
      + 4724544203656004393377615360 * z^6
      + 52856347656902364567262208 * z^7
      + 465679091913989311589888 * z^8
      + 3241701950590658436608 * z^9
      + 17770996948115942400 * z^10
      + 75912420228428800 * z^11
      + 247711342065152 * z^12
      + 596909717504 * z^13
      + 1001728000 * z^14
      + 1046016 * z^15
      + 512 * z^16 := by positivity
    _ = _ := by ring

theorem num_p0_m1_y1 (z : ℝ) (hz : 0 ≤ z) :
    0 < tailNumerator (2*(z+128)+0) (z+128+0) (z+128+(-1)) (1*(z+128+(-1)-1)) := by
  unfold tailNumerator tailD tailF tailA
  calc
    0 < 19807607208860505950353486440792064
      + 2328628219351705106958727528857600 * z^1
      + 127753515077314344169866197909504 * z^2
      + 4338778095332975083209745362944 * z^3
      + 102013826293820882179833802752 * z^4
      + 1758935692345925190980328448 * z^5
      + 22975495911357355281337856 * z^6
      + 231512009244185755549184 * z^7
      + 1814411127670871172096 * z^8
      + 11059906658600779264 * z^9
      + 52006907950194688 * z^10
      + 185265606638080 * z^11
      + 483980833280 * z^12
      + 875303936 * z^13
      + 979968 * z^14
      + 512 * z^15 := by positivity
    _ = _ := by ring

theorem num_p0_0_y1 (z : ℝ) (hz : 0 ≤ z) :
    0 < tailNumerator (2*(z+128)+0) (z+128+0) (z+128+(0)) (1*(z+128+(0)-1)) := by
  unfold tailNumerator tailD tailF tailA
  calc
    0 < 102617966570270185332831569844338688
      + 12034595579615428606808917291384832 * z^1
      + 658641184756124750642040638160896 * z^2
      + 22314791459412845727392274345984 * z^3
      + 523405700979137541660916977664 * z^4
      + 9003015605254490896320723968 * z^5
      + 117318402256661986206066176 * z^6
      + 1179349458687614864663040 * z^7
      + 9220976864996292215808 * z^8
      + 56075015544111571456 * z^9
      + 263063209139368960 * z^10
      + 934930691239424 * z^11
      + 2436703406592 * z^12
      + 4396707840 * z^13
      + 4911104 * z^14
      + 2560 * z^15 := by positivity
    _ = _ := by ring

theorem num_p0_1_y0 (z : ℝ) (hz : 0 ≤ z) :
    0 < tailNumerator (2*(z+128)+0) (z+128+0) (z+128+(1)) (0*(z+128+(1)-1)) := by
  unfold tailNumerator tailD tailF tailA
  calc
    0 < 62187036905220274298040923210121216
      + 7288159635588646400746272461946880 * z^1
      + 398607468237402884168709048369152 * z^2
      + 13495836400511643245662143840256 * z^3
      + 316341447514108763744090783744 * z^4
      + 5437716708286111018517741568 * z^5
      + 70811841705969975671218176 * z^6
      + 711366949764953697126400 * z^7
      + 5558271689874455012352 * z^8
      + 33778794981476940800 * z^9
      + 158360555663506432 * z^10
      + 562443256138752 * z^11
      + 1464922335744 * z^12
      + 2641510912 * z^13
      + 2948608 * z^14
      + 1536 * z^15 := by positivity
    _ = _ := by ring

theorem num_p0_1_y1 (z : ℝ) (hz : 0 ≤ z) :
    0 < tailNumerator (2*(z+128)+0) (z+128+0) (z+128+(1)) (1*(z+128+(1)-1)) := by
  unfold tailNumerator tailD tailF tailA
  calc
    0 < 2952703736275970062701670298449608704
      + 366760132429893438183739187760463872 * z^1
      + 21353696231963636012033758289985536 * z^2
      + 773564862782266556255936685867008 * z^3
      + 19515694411681792678472162181120 * z^4
      + 363568277480120897569960550400 * z^5
      + 5173741939498616565336031232 * z^6
      + 57368100862508599961524224 * z^7
      + 500925266564040568510464 * z^8
      + 3455861535766745553920 * z^9
      + 18774831424890866176 * z^10
      + 79477063772232192 * z^11
      + 256994054011904 * z^12
      + 613645118976 * z^13
      + 1020405760 * z^14
      + 1055744 * z^15
      + 512 * z^16 := by positivity
    _ = _ := by ring

theorem num_p1_0_y0 (z : ℝ) (hz : 0 ≤ z) :
    0 < tailNumerator (2*(z+128)+1) (z+128+1) (z+128+(0)) (0*(z+128+(0)-1)) := by
  unfold tailNumerator tailD tailF tailA
  calc
    0 < 1371380264316319896050668295266919156
      + 171088714587324636724296789605124761 * z^1
      + 10005202456782397019209523313803791 * z^2
      + 364062302030550997448176207382603 * z^3
      + 9225755501780941948801829525072 * z^4
      + 172645752114887754160940023648 * z^5
      + 2467970232822522473807649436 * z^6
      + 27490608820064882959317112 * z^7
      + 241145566439331605876469 * z^8
      + 1671356540125390729376 * z^9
      + 9122407325788845472 * z^10
      + 38798088851669952 * z^11
      + 126049583912224 * z^12
      + 302412975104 * z^13
      + 505284608 * z^14
      + 525312 * z^15
      + 256 * z^16 := by positivity
    _ = _ := by ring

theorem num_p1_0_y1 (z : ℝ) (hz : 0 ≤ z) :
    0 < tailNumerator (2*(z+128)+1) (z+128+1) (z+128+(0)) (1*(z+128+(0)-1)) := by
  unfold tailNumerator tailD tailF tailA
  calc
    0 < 32303936376248059865709362817056831
      + 3776527129951473162929542468563984 * z^1
      + 206032454845255089728194237405429 * z^2
      + 6958278986388017490948802720160 * z^3
      + 162692052906532081042910687618 * z^4
      + 2789532599910091669754447617 * z^5
      + 36234461809188408850941214 * z^6
      + 363084025024788801318923 * z^7
      + 2829744725709415328832 * z^8
      + 17153083327812789008 * z^9
      + 80210675463837760 * z^10
      + 284149937546400 * z^11
      + 738182519296 * z^12
      + 1327634432 * z^13
      + 1478144 * z^14
      + 768 * z^15 := by positivity
    _ = _ := by ring

theorem num_p1_1_y1 (z : ℝ) (hz : 0 ≤ z) :
    0 < tailNumerator (2*(z+128)+1) (z+128+1) (z+128+(1)) (1*(z+128+(1)-1)) := by
  unfold tailNumerator tailD tailF tailA
  calc
    0 < 1617430564264741501090050064042555256
      + 199778904106621236071484487500049052 * z^1
      + 11566383203180802279059672108119679 * z^2
      + 416651976806417031173331076745397 * z^3
      + 10452207098791728981939603866326 * z^4
      + 193620910100991376229151221711 * z^5
      + 2739732784443455935690731750 * z^6
      + 30206880325815289168680412 * z^7
      + 262261765688469033263505 * z^8
      + 1799034911106148710360 * z^9
      + 9717957166975350992 * z^10
      + 40902586485878176 * z^11
      + 131503188890208 * z^12
      + 312197090176 * z^13
      + 516151040 * z^14
      + 530944 * z^15
      + 256 * z^16 := by positivity
    _ = _ := by ring

def rationalGap (n a0 : ℝ) : ℝ :=
  (n-a0-1)/((a0+4/n)*(a0+1+4/n)-(n-a0-1))

def tailB (n a0 a : ℝ) : ℝ := (a-a0)*(a+a0-n-1)

def comparisonGap (n a0 a t : ℝ) : ℝ :=
  rationalGap n a0 + (tailB n a0 a+2*t)/n

def traceComparison (n a0 a t : ℝ) : ℝ :=
  let d := comparisonGap n a0 a t
  (a+d)*d-t-(n-a-1)*(d+1)/(a+d+1)

private theorem rationalGap_estimate {n a0 : ℝ} (hn : 256 ≤ n)
    (haL : n/2 ≤ a0) (haU : a0 ≤ n/2+1/2) :
    0 < rationalGap n a0 ∧ 31/32 ≤ (n/2)*rationalGap n a0 := by
  let b : ℝ := n/2
  have hb : 128 ≤ b := by dsimp [b]; linarith
  have hnpos : 0<n := by linarith
  have hlow : b≤a0 := haL
  have hupp : a0≤b+1/2 := haU
  have hdnon : 0 ≤ 4/n := by positivity
  have hd : 4/n ≤ (1/64 : ℝ) := by
    apply (div_le_iff₀ hnpos).2
    linarith
  let K := (a0+4/n)*(a0+1+4/n)-(n-a0-1)
  have hKL : b^2+1≤K := by
    have lo1 : b ≤ a0+4/n := by linarith
    have lo2 : b+1 ≤ a0+1+4/n := by linarith
    have hmul := mul_le_mul lo1 lo2 (by linarith : 0≤b+1) (by linarith : 0≤a0+4/n)
    dsimp [K,b] at *
    nlinarith
  have hKU : K ≤ b^2+2*b+6 := by
    have h1 : a0+4/n ≤ b+1/2+1/64 := by linarith
    have h2 : a0+1+4/n ≤ b+3/2+1/64 := by linarith
    have hmul := mul_le_mul h1 h2 (by linarith : 0≤a0+1+4/n)
      (by linarith : 0≤b+1/2+1/64)
    dsimp [K,b] at *
    nlinarith
  have hL : b-3/2 ≤ n-a0-1 := by dsimp [b] at *; linarith
  have hK : 0<K := by nlinarith [sq_nonneg b]
  constructor
  · exact div_pos (by linarith) hK
  · change 31/32 ≤ b*((n-a0-1)/K)
    rw [← mul_div_assoc]
    apply (le_div_iff₀ hK).2
    have hbl : 0≤b := by linarith
    have hmul := mul_le_mul_of_nonneg_left hL hbl
    nlinarith [mul_nonneg (by linarith : 0≤b-128) hbl]

private theorem trace_normalized {n a0 a t : ℝ} (hn : 0<n) :
    traceComparison n a0 a t =
      normMargin (n/2) (a-n/2) (comparisonGap n a0 a t) (tailB n a0 a)
        ((n/2)*rationalGap n a0) := by
  let d := comparisonGap n a0 a t
  have hmul : (n/2)*d = (n/2)*rationalGap n a0 + tailB n a0 a/2+t := by
    unfold d comparisonGap
    field_simp [hn.ne']
    ring
  unfold traceComparison normMargin
  change (a+d)*d-t-(n-a-1)*(d+1)/(a+d+1) =
    d^2+(a-n/2)*d+tailB n a0 a/2+(n/2)*rationalGap n a0 -
      (d+1)*((n/2-(a-n/2)-1)/(n/2+(a-n/2)+d+1))
  rw [show n/2-(a-n/2)-1=n-a-1 by ring,
      show n/2+(a-n/2)+d+1=a+d+1 by ring]
  have hfrac : (n-a-1)*(d+1)/(a+d+1) = (d+1)*((n-a-1)/(a+d+1)) := by ring
  rw [hfrac]
  nlinarith

private theorem tail_F_ratio {n a0 a t : ℝ} (hn : 0<n) (hD : 0<tailD n a0) :
    tailF n a0 a t/tailD n a0 = comparisonGap n a0 a t := by
  have ha : tailA n a0 ≠ 0 := by
    intro hz
    simp [tailD,hz] at hD
  have den : (a0+4/n)*(a0+1+4/n)-(n-a0-1) = tailA n a0/n^2 := by
    unfold tailA
    field_simp [hn.ne']
  unfold comparisonGap rationalGap tailD tailF tailB
  rw [den]
  field_simp [hn.ne',ha] <;> ring

theorem polynomial_certifies_trace {n a0 a t : ℝ} (hn : 256≤n)
    (haLo : n/2≤a0) (haHi : a0≤n/2+1/2) (ha : 0≤a) (ht : 0≤t)
    (hB : 0≤tailB n a0 a) (hpoly : 0<tailNumerator n a0 a t) :
    0 < traceComparison n a0 a t := by
  have hD := rational_denominator_positive hn haLo
  have hEq := tail_F_ratio (by linarith : 0<n) hD (a := a) (t := t)
  obtain ⟨hr,_⟩ := rationalGap_estimate hn haLo haHi
  have hq : 0≤comparisonGap n a0 a t := by
    unfold comparisonGap
    have hnu := div_nonneg (show 0≤tailB n a0 a+2*t by linarith) (show 0≤n by linarith)
    linarith
  have hF : 0 ≤ tailF n a0 a t := by
    have he := (le_div_iff₀ hD).1 (show 0 ≤ tailF n a0 a t/tailD n a0 by simpa [hEq] using hq)
    simpa using he
  have hh := cleared_trace_margin hD hF ha hpoly
  change 0 < (a+tailF n a0 a t/tailD n a0)*(tailF n a0 a t/tailD n a0)-t-
    (n-a-1)*(tailF n a0 a t/tailD n a0+1)/(a+tailF n a0 a t/tailD n a0+1) at hh
  simpa [traceComparison,hEq] using hh


private theorem large_margin_reduction {n a0 a t E : ℝ} (hn : 256≤n)
    (haLo : n/2≤a0) (haHi : a0≤n/2+1/2)
    (ha : 1≤a) (ht : 0≤t) (hE : 0≤E) (hB : 0≤tailB n a0 a)
    (hspec : -3/2 < a-n/2 → a-n/2 < 3/2 → Special (a-n/2) (tailB n a0 a))
    (hsplit : a-2≤E ∨ ∃ y : Nat, t=(y:ℝ)*(a-1))
    (hpoly : -3/2 < a-n/2 → a-n/2 < 3/2 → t=0 ∨ t=a-1 → 0<tailNumerator n a0 a t) :
    0 < traceComparison n a0 a t + E/(a+comparisonGap n a0 a t+1) := by
  let b := n/2
  let s := a-b
  let d := comparisonGap n a0 a t
  let B := tailB n a0 a
  let eta := b*rationalGap n a0
  have hnp : 0<n := by linarith
  have hb : 128≤b := by dsimp [b]; linarith
  obtain ⟨hr,hEta⟩ := rationalGap_estimate hn haLo haHi
  have hd : 0≤d := by
    unfold d comparisonGap
    have hnu := div_nonneg (show 0≤tailB n a0 a+2*t by linarith) hnp.le
    linarith
  have hgainNon : 0≤E/(a+d+1) := div_nonneg hE (by linarith)
  have hBs : s*(s-1)≤B := by
    have he : 0≤a0-n/2 := by linarith
    have he' : 0≤1-(a0-n/2) := by linarith
    have hmul := mul_nonneg he he'
    unfold B tailB s b
    nlinarith
  rw [trace_normalized hnp]
  change 0 < normMargin b s d B eta + E/(a+d+1)
  by_cases hhigh : 3/2≤s
  · have hh := upper_clique_margin hb hhigh hd hBs hEta
    linarith
  by_cases hlow : s≤ -3/2
  · let u := -s
    have hu : 3/2≤u := by dsimp [u]; linarith
    have huB : u^2+u≤B := by dsimp [u]; nlinarith
    have hsEq : -u=s := by dsimp [u]; ring
    by_cases hnear : u≤b/2
    · have hh := near_lower_clique_margin hb hu hnear hd huB hEta
      rw [hsEq] at hh
      linarith
    · have huBound : u≤b-1 := by dsimp [u,s]; linarith
      have hq : u^2≤n*d := by
        have hdEq : n*d=n*rationalGap n a0+B+2*t := by
          unfold d comparisonGap B
          field_simp [hnp.ne']
          ring
        nlinarith [mul_nonneg hnp.le hr.le]
      have hq' : u^2≤2*b*d := by dsimp [b]; nlinarith
      have hh := far_lower_clique_margin hb (by linarith : b/2≤u) huBound hd hq' huB hEta
      rw [hsEq] at hh
      linarith
  have hS : Special s B := hspec (by exact lt_of_not_ge hlow) (by exact lt_of_not_ge hhigh)
  have hSbound : -1≤s := by
    rcases hS with ⟨hs,_⟩ | ⟨hs,_⟩ | ⟨hs,_⟩ | ⟨hs,_⟩ | ⟨hs,_⟩ <;>
      rw [hs] <;> norm_num
  rcases hsplit with hInter | ⟨y,hy⟩
  · have hE' : b-3≤E := by dsimp [s] at hSbound; linarith
    have hh := intermediate_degree_margin hb hS hd hEta hE'
    rwa [show b+s+d+1=a+d+1 by dsimp [s]; ring] at hh
  · by_cases hy2 : 2≤y
    · have ha2 : b-2≤a-1 := by dsimp [s] at hSbound; linarith
      have haPos : 0≤a-1 := by linarith
      have hy2' : (2:ℝ)≤y := by exact_mod_cast hy2
      have hT : 2*(a-1)≤t := by
        rw [hy]
        exact mul_le_mul_of_nonneg_right hy2' haPos
      have hstep : 63/32≤d := by
        have hq : (63/32:ℝ) ≤ (tailB n a0 a+2*t)/n := by
          apply (le_div_iff₀ hnp).2
          dsimp [b] at ha2 hb
          linarith
        unfold d comparisonGap
        linarith
      have hh := multiple_high_degree_margin hb hS hstep hEta
      linarith
    · have hy01 : y=0∨y=1 := by omega
      have ht01 : t=0∨t=a-1 := by rcases hy01 with h|h <;> simp_all
      have hh := polynomial_certifies_trace hn haLo haHi (by linarith) ht hB (hpoly (lt_of_not_ge hlow) (lt_of_not_ge hhigh) ht01)
      rw [trace_normalized hnp] at hh
      linarith


private theorem even_nonnegative {m a : Nat} :
    0 ≤ tailB (2*(m:ℝ)) m a := by
  unfold tailB
  have h : (a:ℝ)+m-2*(m:ℝ)-1=(a:ℝ)-m-1 := by ring
  rw [h]
  by_cases hle : a≤m
  · have hle' : (a:ℝ)≤m := by exact_mod_cast hle
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  · have hge : m+1≤a := by omega
    have hge' : (m:ℝ)+1≤a := by exact_mod_cast hge
    exact mul_nonneg (by linarith) (by linarith)

private theorem odd_nonnegative {m a : Nat} :
    0 ≤ tailB (2*(m:ℝ)+1) ((m:ℝ)+1) a := by
  unfold tailB
  have h : ((a:ℝ)+(m+1)-(2*(m:ℝ)+1)-1) = (a:ℝ)-(m+1) := by ring
  rw [h]
  exact mul_self_nonneg _

private theorem even_close {m a : Nat} (hl : -3/2 < (a:ℝ)-m)
    (hu : (a:ℝ)-m < 3/2) : a+1=m ∨ a=m ∨ a=m+1 := by
  have hn1 : ¬a+2≤m := by
    intro ha
    have h : (a:ℝ)+2≤m := by exact_mod_cast ha
    linarith
  have hn2 : ¬m+2≤a := by
    intro ha
    have h : (m:ℝ)+2≤a := by exact_mod_cast ha
    linarith
  omega

private theorem odd_close {m a : Nat} (hl : -3/2 < (a:ℝ)-(2*(m:ℝ)+1)/2)
    (hu : (a:ℝ)-(2*(m:ℝ)+1)/2 < 3/2) : a=m ∨ a=m+1 := by
  have hn1 : ¬a+1≤m := by
    intro ha
    have h : (a:ℝ)+1≤m := by exact_mod_cast ha
    linarith
  have hn2 : ¬m+2≤a := by
    intro ha
    have h : (m:ℝ)+2≤a := by exact_mod_cast ha
    linarith
  omega

theorem tail_even (m a t E : Nat) (hm : 128≤m) (ha : 1≤a)
    (hneq : a≠m ∨ 0<t)
    (hprofile : (a:ℝ)-2≤E ∨ ∃ y : Nat, (t:ℝ)=(y:ℝ)*((a:ℝ)-1)) :
    0 < traceComparison (2*(m:ℝ)) m a t + E/(a+comparisonGap (2*(m:ℝ)) m a t+1) := by
  have hm' : (128:ℝ)≤m := by exact_mod_cast hm
  have ha' : (1:ℝ)≤a := by exact_mod_cast ha
  refine large_margin_reduction (a0 := (m:ℝ)) (by linarith) (by linarith) (by linarith)
    ha' (by positivity) (by positivity) even_nonnegative ?_ hprofile ?_
  · intro hl hu
    have hl' : -3/2 < (a:ℝ)-m := by linarith
    have hu' : (a:ℝ)-m < 3/2 := by linarith
    rcases even_close hl' hu' with hd | hd | hd
    · have had : (a:ℝ)+1=m := by exact_mod_cast hd
      unfold Special tailB
      left
      rw [show (a:ℝ)=(m:ℝ)-1 by linarith]
      constructor <;> ring
    · subst a
      unfold Special tailB
      right; left
      constructor <;> ring
    · subst a
      unfold Special tailB
      right; right; left
      constructor <;> push_cast <;> ring
  · intro hl hu ht
    have hl' : -3/2 < (a:ℝ)-m := by linarith
    have hu' : (a:ℝ)-m < 3/2 := by linarith
    have hz : 0 ≤ (m:ℝ)-128 := by linarith
    rcases even_close hl' hu' with hd | hd | hd
    · have had : (a:ℝ)+1=m := by exact_mod_cast hd
      have hh : (a:ℝ)=(m:ℝ)-1 := by linarith
      rw [hh] at ht ⊢
      rcases ht with h|h
      · rw [h]
        convert num_p0_m1_y0 ((m:ℝ)-128) hz using 1 <;> ring
      · rw [h]
        convert num_p0_m1_y1 ((m:ℝ)-128) hz using 1 <;> ring
    · subst a
      rcases ht with h|h
      · rcases hneq with hn|hn
        · contradiction
        · have htpos : (0:ℝ)<t := by exact_mod_cast hn
          linarith
      · rw [h]
        convert num_p0_0_y1 ((m:ℝ)-128) hz using 1 <;> ring
    · have hh : (a:ℝ)=(m:ℝ)+1 := by exact_mod_cast hd
      rw [hh] at ht ⊢
      rcases ht with h|h
      · rw [h]
        convert num_p0_1_y0 ((m:ℝ)-128) hz using 1 <;> ring
      · rw [h]
        convert num_p0_1_y1 ((m:ℝ)-128) hz using 1 <;> ring

theorem tail_odd (m a t E : Nat) (hm : 128≤m) (ha : 1≤a)
    (hneq : a≠m+1 ∨ 0<t)
    (hprofile : (a:ℝ)-2≤E ∨ ∃ y : Nat, (t:ℝ)=(y:ℝ)*((a:ℝ)-1)) :
    0 < traceComparison (2*(m:ℝ)+1) ((m:ℝ)+1) a t +
      E/(a+comparisonGap (2*(m:ℝ)+1) ((m:ℝ)+1) a t+1) := by
  have hm' : (128:ℝ)≤m := by exact_mod_cast hm
  have ha' : (1:ℝ)≤a := by exact_mod_cast ha
  refine large_margin_reduction (a0 := (m:ℝ)+1) (by linarith) (by linarith) (by linarith)
    ha' (by positivity) (by positivity) odd_nonnegative ?_ hprofile ?_
  · intro hl hu
    rcases odd_close hl hu with hd | hd
    · subst a
      unfold Special tailB
      right; right; right; left
      constructor <;> ring
    · subst a
      unfold Special tailB
      right; right; right; right
      constructor <;> push_cast <;> ring
  · intro hl hu ht
    have hz : 0 ≤ (m:ℝ)-128 := by linarith
    rcases odd_close hl hu with hd | hd
    · subst a
      rcases ht with h|h
      · rw [h]
        convert num_p1_0_y0 ((m:ℝ)-128) hz using 1 <;> ring
      · rw [h]
        convert num_p1_0_y1 ((m:ℝ)-128) hz using 1 <;> ring
    · subst a
      rcases ht with h|h
      · rcases hneq with hn|hn
        · contradiction
        · have htpos : (0:ℝ)<t := by exact_mod_cast hn
          linarith
      · rw [h]
        push_cast
        convert num_p1_1_y1 ((m:ℝ)-128) hz using 1 <;> ring


def degreeExcess (ds : List Nat) : Nat := (ds.map (fun d => d-1)).sum
def degreeGap (a : Nat) (ds : List Nat) : Nat :=
  (ds.map (fun d => (d-1)*(a-d))).sum

private theorem term_le_degreeGap {a d : Nat} {ds : List Nat} (hm : d ∈ ds) :
    (d-1)*(a-d) ≤ degreeGap a ds := by
  induction ds with
  | nil => simp at hm
  | cons e es ih =>
    simp only [List.mem_cons] at hm
    simp only [degreeGap, List.map_cons, List.sum_cons]
    rcases hm with h|h
    · subst e
      omega
    · have hb := ih h
      unfold degreeGap at hb
      omega

theorem profile_alternatives {a : Nat} (ha : 1≤a) (ds : List Nat)
    (hd : ∀ d ∈ ds, 1≤d ∧ d≤a) :
    (a:ℝ)-2 ≤ degreeGap a ds ∨
      ∃ y : Nat, (degreeExcess ds:ℝ) = (y:ℝ)*((a:ℝ)-1) := by
  by_cases h : ∃ d ∈ ds, 1<d ∧ d<a
  · obtain ⟨d,hm,h1,h2⟩ := h
    have ht := term_le_degreeGap (a := a) hm
    have hdLo : (2:ℝ)≤d := by exact_mod_cast (show 2≤d by omega)
    have hdHi : (d:ℝ)+1≤a := by exact_mod_cast (show d+1≤a by omega)
    have ht' : (((d-1)*(a-d):Nat):ℝ)≤degreeGap a ds := by exact_mod_cast ht
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 1≤d), Nat.cast_sub (by omega : d≤a)] at ht'
    norm_num at ht'
    left
    calc
      (a:ℝ)-2 = ((d:ℝ)-1)*((a:ℝ)-d)-((d:ℝ)-2)*((a:ℝ)-d-1) := by ring
      _ ≤ ((d:ℝ)-1)*((a:ℝ)-d) := sub_le_self _ (mul_nonneg (by linarith) (by linarith))
      _ ≤ degreeGap a ds := ht'
  · right
    have hh : ∀ d ∈ ds, d=1∨d=a := by
      intro d hm
      obtain ⟨hlo,hhi⟩ := hd d hm
      by_contra! hx
      exact h ⟨d,hm,by omega,by omega⟩
    clear hd h
    induction ds with
    | nil => exact ⟨0, by simp [degreeExcess]⟩
    | cons d es ih =>
      obtain ⟨y,hy⟩ := ih (fun k hk => hh k (by simp [hk]))
      have hl := hh d (by simp)
      rcases hl with hl | hl
      · subst d
        exact ⟨y, by simpa [degreeExcess] using hy⟩
      · subst d
        refine ⟨y+1,?_⟩
        simp only [degreeExcess,List.map_cons,List.sum_cons,Nat.cast_add,Nat.cast_one]
        rw [Nat.cast_sub ha]
        simp only [Nat.cast_one]
        unfold degreeExcess at hy
        rw [hy]
        ring

/-- Scalar trace inequality for every degree profile at even order at least 256,
apart from the claimed maximizing degree-one profile. -/
theorem tail_even_degree_profiles (m a : Nat) (hm : 128≤m) (ha : 1≤a)
    (ds : List Nat) (hd : ∀ d ∈ ds, 1≤d ∧ d≤a)
    (hneq : a≠m ∨ 0<degreeExcess ds) :
    let n := 2*(m:ℝ)
    let t := degreeExcess ds
    0 < traceComparison n m a t + degreeGap a ds/(a+comparisonGap n m a t+1) := by
  exact tail_even m a (degreeExcess ds) (degreeGap a ds) hm ha hneq (profile_alternatives ha ds hd)

/-- Corresponding scalar trace inequality at odd order at least 257. -/
theorem tail_odd_degree_profiles (m a : Nat) (hm : 128≤m) (ha : 1≤a)
    (ds : List Nat) (hd : ∀ d ∈ ds, 1≤d ∧ d≤a)
    (hneq : a≠m+1 ∨ 0<degreeExcess ds) :
    let n := 2*(m:ℝ)+1
    let t := degreeExcess ds
    0 < traceComparison n ((m:ℝ)+1) a t +
      degreeGap a ds/(a+comparisonGap n ((m:ℝ)+1) a t+1) := by
  exact tail_odd m a (degreeExcess ds) (degreeGap a ds) hm ha hneq (profile_alternatives ha ds hd)


end
end Pineapple
