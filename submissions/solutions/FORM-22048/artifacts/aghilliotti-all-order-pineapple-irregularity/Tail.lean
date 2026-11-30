import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Logic.Equiv.Fin.Basic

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

namespace PineappleSchur

open scoped BigOperators

noncomputable section
variable {C I : Type*} [Fintype C] [Fintype I]

def S (u : C → ℝ) : ℝ := ∑ j,u j
def D (u v : C → ℝ) : ℝ := ∑ j,u j*v j

lemma sum_scale (x : ℝ) (u : C → ℝ) : S (fun i=>x*u i)=x*S u := by
  exact (Finset.mul_sum ..).symm

lemma sum_sub (u v : C → ℝ) : S (fun i=>u i-v i)=S u-S v := by
  unfold S
  exact Finset.sum_sub_distrib _ _

lemma dot_scale (x : ℝ) (u v : C → ℝ) : D (fun i=>x*u i) v=x*D u v := by
  unfold D
  simp only [mul_assoc,Finset.mul_sum]

lemma dot_sub (u v w : C → ℝ) : D (fun i=>u i-v i) w=D u w-D v w := by
  unfold D
  simp only [sub_mul,Finset.sum_sub_distrib]

lemma dot_comm (u v : C → ℝ) : D u v=D v u := by
  unfold D
  simp only [mul_comm]

lemma dot_nonneg (u : C → ℝ) : 0≤D u u :=
  Finset.sum_nonneg (fun _ _=>mul_self_nonneg _)

def B (α : ℝ) (u v : C → ℝ) : ℝ := D u v-S u*S v/α

lemma B_smul (α k : ℝ) (u v : C → ℝ) : B α (fun i=>k*u i) v=k*B α u v := by
  unfold B
  rw [dot_scale,sum_scale]
  ring

lemma B_sub (α : ℝ) (u v w : C → ℝ) :
    B α (fun i=>u i-v i) w=B α u w-B α v w := by
  unfold B
  rw [dot_sub,sum_sub]
  ring

lemma B_comm (α : ℝ) (u v : C → ℝ) : B α u v=B α v u := by
  unfold B
  rw [dot_comm u v, mul_comm (S u)]

lemma B_nonneg (α : ℝ) (hα : 0<α) (hk : (Fintype.card C:ℝ)≤α) (u : C → ℝ) :
    0≤B α u u := by
  have hs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u (fun _=> (1:ℝ))
  have hs' : (S u)^2 ≤ D u u*(Fintype.card C:ℝ) := by
    simpa [S,D,pow_two] using hs
  have hsu := hs'.trans (mul_le_mul_of_nonneg_left hk (dot_nonneg u))
  unfold B
  rw [sub_nonneg]
  apply (div_le_iff₀ hα).mpr
  nlinarith only [hsu]

lemma B_cauchy (α : ℝ) (hα : 0<α) (hk : (Fintype.card C:ℝ)≤α) (u v : C → ℝ)
    (hv : 0<B α v v) : (B α u v)^2 ≤ B α u u*B α v v := by
  let a := B α v v
  let b := B α u v
  have hz := B_nonneg α hα hk (fun i=>a*u i-b*v i)
  have hlin : ∀ w : C → ℝ, B α (fun i=>a*u i-b*v i) w=a*B α u w-b*B α v w := by
    intro w
    rw [B_sub,B_smul,B_smul]
  rw [hlin,B_comm α u,B_comm α v,hlin,hlin,B_comm α v u] at hz
  have he : B α v v * (B α u u*B α v v-(B α u v)^2) ≥ 0 := by
    dsimp [a,b] at hz
    nlinarith only [hz]
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right he hv)

lemma mask_dual (α δ : ℝ) (hδ : 0<δ) (hEq : α=Fintype.card C+δ)
    (p : C → ℝ) (hp : ∀ j,p j=0 ∨ p j=1) :
    ∃ z : C → ℝ, (∀ u, B α u z=D p u) ∧ D p z=S p+(S p)^2/δ := by
  let d := S p
  let w := d/δ
  let z : C → ℝ := fun i=>p i+w
  have hα : 0<α := by rw [hEq]; positivity
  have hk : (Fintype.card C:ℝ)≤α := by rw [hEq]; linarith
  have hsum : S z=d+(Fintype.card C:ℝ)*w := by
    simp [S,z,d,Finset.sum_add_distrib]
  have hdot : ∀ v : C → ℝ, D v z=D p v+w*S v := by
    intro v
    have haux : (∑ i, v i*w)=w*S v := by
      unfold S
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    unfold D
    change (∑ i,v i*(p i+w))=(∑ i,p i*v i)+w*S v
    simp only [mul_add,Finset.sum_add_distrib,haux]
    simp only [mul_comm]
  have hdp : D p p=d := by
    unfold D d S
    apply Finset.sum_congr rfl
    intro i _
    rcases hp i with h|h <;> simp [h]
  have halpha : S z/α=w := by
    rw [div_eq_iff hα.ne',hsum]
    dsimp [w]
    field_simp [hδ.ne']
    rw [hEq]
    ring
  have hz (v : C → ℝ) : B α v z=D p v := by
    unfold B
    rw [hdot, mul_div_assoc,halpha]
    ring
  have hpz : D p z=d+d^2/δ := by rw [hdot,hdp]; dsimp [w,d]; ring
  exact ⟨z,hz,hpz⟩

lemma mask_dot_bound (α δ : ℝ) (hδ : 0<δ) (hEq : α=Fintype.card C+δ)
    (p u : C → ℝ) (hp : ∀ j,p j=0 ∨ p j=1) (hd : 0<S p) :
    (D p u)^2 ≤ (S p+(S p)^2/δ)*B α u u := by
  obtain ⟨z,hz,hpz⟩ := mask_dual α δ hδ hEq p hp
  have hα : 0<α := by rw [hEq]; positivity
  have hk : (Fintype.card C:ℝ)≤α := by rw [hEq]; linarith
  have hzpos : 0<B α z z := by
    rw [hz,hpz]
    exact add_pos_of_pos_of_nonneg hd (div_nonneg (sq_nonneg _) hδ.le)
  have h := B_cauchy α hα hk u z hzpos
  rw [hz,hz,hpz,mul_comm] at h
  exact h

def adjValue (p : I → C → ℝ) (u : C → ℝ) (v : I → ℝ) : ℝ :=
  (S u)^2-D u u+2*∑ i,v i*D (p i) u

def mass (u : C → ℝ) (v : I → ℝ) : ℝ := D u u+D v v

lemma complete_squares (p : I → C → ℝ) (u : C → ℝ) (v : I → ℝ)
    (x : ℝ) (hx : 0<x) :
    x*(x*mass u v-adjValue p u v)
      = x*(x+1)*B (x+1) u u - (∑ i,(D (p i) u)^2) + ∑ i,(x*v i - D (p i) u)^2 := by
  have hs :
      (∑ i,(x*v i - D (p i) u)^2)
      = x^2*D v v-2*x*(∑ i,v i*D (p i) u)+(∑ i,(D (p i) u)^2) := by
    unfold D
    rw [Finset.mul_sum,Finset.mul_sum]
    rw [← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hs]
  unfold mass adjValue B
  field_simp [show x+1≠0 by linarith]
  ring

lemma dot_pos {u : C → ℝ} (hu : u ≠ 0) : 0<D u u := by
  have he : ∃ i,u i≠0 := by
    by_contra! hh
    exact hu (funext hh)
  obtain ⟨i,hi⟩ := he
  have h := Finset.single_le_sum (s:=Finset.univ) (f:=fun i=>u i*u i)
    (fun j _=>mul_self_nonneg (u j)) (Finset.mem_univ i)
  unfold D
  exact (mul_self_pos.mpr hi).trans_le h

lemma B_pos (α δ : ℝ) (hδ : 0<δ) (hEq : α=Fintype.card C+δ) {u : C → ℝ}
    (hu : u≠0) : 0<B α u u := by
  have hα : 0<α := by rw [hEq]; positivity
  have hs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u (fun _=> (1:ℝ))
  have hd := dot_pos hu
  have hs' : (S u)^2 ≤ D u u*(Fintype.card C:ℝ) := by
    simpa [S,D,pow_two] using hs
  have hlt : (S u)^2 < D u u*α := by
    apply hs'.trans_lt
    rw [hEq]
    nlinarith only [mul_pos hd hδ]
  unfold B
  rw [sub_pos]
  exact (div_lt_iff₀ hα).mpr (by nlinarith only [hlt])

theorem spectral_upper (p : I → C → ℝ) (hp : ∀ i j,p i j=0 ∨ p i j=1)
    (hd : ∀ i,0<S (p i)) (x δ : ℝ) (hx : 0<x) (hδ : 0<δ)
    (hEq : x+1=Fintype.card C+δ)
    (budget : (∑ i, (S (p i)+(S (p i))^2/δ)) < x*(x+1)) :
    ∀ u v, u≠0 ∨ v≠0 → adjValue p u v < x*mass u v := by
  intro u v hu
  by_cases hz : u=0
  · subst u
    obtain h|hv := hu
    · contradiction
    · have hpos := mul_pos hx (dot_pos hv)
      simpa [adjValue,mass,S,D,Pi.zero_apply] using hpos
  have hb := B_pos (x+1) δ hδ hEq hz
  have hcols : (∑ i,(D (p i) u)^2) ≤ (∑ i,(S (p i)+(S (p i))^2/δ))*B (x+1) u u := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum (fun i _=>mask_dot_bound (x+1) δ hδ hEq (p i) u (hp i) (hd i))
  have hbound := mul_lt_mul_of_pos_right budget hb
  have hh := complete_squares p u v x hx
  have hrem : 0≤∑ i,(x*v i-D (p i) u)^2 := Finset.sum_nonneg (fun _ _=>sq_nonneg _)
  have h : 0<x*(x*mass u v-adjValue p u v) := by
    rw [hh]
    nlinarith only [hcols,hbound,hrem]
  exact sub_pos.mp (pos_of_mul_pos_right h hx.le)

theorem one_mask_lower (p : C → ℝ) (hp : ∀ j,p j=0 ∨ p j=1)
    (hd : 0<S p) (x δ : ℝ) (hx : 0<x) (hδ : 0<δ)
    (hEq : x+1=Fintype.card C+δ)
    (budget : x*(x+1) < (Fintype.card I:ℝ)*(S p+(S p)^2/δ)) :
    ∃ (u : C → ℝ) (v : I → ℝ), x*mass u v < adjValue (fun _=>p) u v := by
  obtain ⟨z,hz,hpz⟩ := mask_dual (x+1) δ hδ hEq p hp
  let v : I → ℝ := fun _=>D p z/x
  have hpos : 0<D p z := by
    rw [hpz]
    exact add_pos_of_pos_of_nonneg hd (div_nonneg (sq_nonneg _) hδ.le)
  have h := complete_squares (fun _=>p) z v x hx
  have hv : ∀ i, x*v i-D p z=0 := by
    intro i
    dsimp [v]
    field_simp [hx.ne']
    ring
  have hs : (∑ i : I,(x*v i - D p z)^2)=0 := by simp [hv]
  have hconst : (∑ i : I,(D p z)^2)=(Fintype.card I:ℝ)*(D p z)^2 := by simp
  change x*(x*mass z v-adjValue (fun _=>p) z v)
    =x*(x+1)*B (x+1) z z-(∑ i : I,(D p z)^2)+∑ i,(x*v i-D p z)^2 at h
  rw [hs,hconst,hz] at h
  rw [← hpz] at budget
  have hn : x*(x*mass z v-adjValue (fun _=>p) z v)<0 := by
    rw [h]
    nlinarith only [mul_lt_mul_of_pos_right budget hpos]
  exact ⟨z,v,sub_neg.mp (neg_of_mul_neg_right hn hx.le)⟩


lemma budget_from_degrees (d : I → ℝ) (a x : ℝ) (hδ : 0<x-a) (hx : 0<x)
    (h : 0<x*(x-a) - (∑ i,d i) +
      ((Fintype.card I:ℝ)*a + ∑ i,(d i-1)*(a-d i))/(x+1)) :
    (∑ i,(d i+(d i)^2/(x-a))) < x*(x+1) := by
  have hx1 : 0<x+1 := by linarith
  have hE : (Fintype.card I:ℝ)*a+∑ i,(d i-1)*(a-d i)
      =(a+1)*(∑ i,d i)-∑ i,(d i)^2 := by
    have hs : (∑ i,(d i-1)*(a-d i)) =
        ∑ i,((a+1)*d i-(d i)^2-a) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [hs]
    simp only [Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_const,
      Finset.card_univ,nsmul_eq_mul]
    ring
  have h' : (∑ i,d i)*(x+1) <
      x*(x-a)*(x+1)+(a+1)*(∑ i,d i)-∑ i,(d i)^2 := by
    rw [hE] at h
    have hh := mul_pos h hx1
    rw [add_mul,div_mul_cancel₀ _ hx1.ne'] at hh
    nlinarith only [hh]
  simp only [Finset.sum_add_distrib]
  rw [← Finset.sum_div]
  have hh : (∑ i,(d i)^2)/(x-a) < x*(x+1)-(∑ i,d i) := by
    apply (div_lt_iff₀ hδ).mpr
    nlinarith only [h']
  linarith only [hh]

theorem profile_spectral_upper (p : I → C → ℝ) (hp : ∀ i j,p i j=0 ∨ p i j=1)
    (hd : ∀ i,0<S (p i)) (a x : ℝ) (hx : 0<x) (hδ : 0<x-a)
    (hclique : (Fintype.card C:ℝ)=a+1)
    (h : 0<x*(x-a) - (∑ i,S (p i)) +
      ((Fintype.card I:ℝ)*a+∑ i,(S (p i)-1)*(a-S (p i)))/(x+1)) :
    ∀ u v, u≠0 ∨ v≠0 → adjValue p u v < x*mass u v := by
  exact spectral_upper p hp hd x (x-a) hx hδ (by linarith)
    (budget_from_degrees (fun i=>S (p i)) a x hδ hx h)

lemma mask_degree (p : C → ℝ) (hp : ∀ j,p j=0 ∨ p j=1) :
    S p = ((Finset.univ.filter (fun j=>p j=1)).card:ℝ) := by
  classical
  unfold S
  have h : (∑ j,p j) = ∑ j, if p j=1 then (1:ℝ) else 0 := by
    apply Finset.sum_congr rfl
    intro j _
    rcases hp j with h|h <;> simp [h]
  rw [h,← Finset.sum_filter]
  simp


open Matrix
open scoped Matrix

def splitGraph (p : I → C → ℝ) : SimpleGraph (C ⊕ I) where
  Adj
    | .inl j, .inl k => j ≠ k
    | .inl j, .inr i => p i j=1
    | .inr i, .inl j => p i j=1
    | .inr _, .inr _ => False
  symm := by constructor; intro a b h; cases a <;> cases b <;> first | exact Ne.symm h | exact h
  loopless := by constructor; intro a; cases a <;> simp

lemma adjacency_value (p : I → C → ℝ) (hp : ∀ i j,p i j=0 ∨ p i j=1)
    (u : C → ℝ) (v : I → ℝ) :
    let _ : DecidableRel (splitGraph p).Adj := fun _ _=>Classical.propDecidable _
    let A := (splitGraph p).adjMatrix ℝ
    let z := Sum.elim u v
    z ⬝ᵥ (A *ᵥ z) = adjValue p u v := by
  classical
  intro _ A z
  have hclique (j : C) :
      (A *ᵥ z) (.inl j) = S u-u j + ∑ i,v i*p i j := by
    change (∑ k,A (.inl j) k*z k) = _
    rw [Fintype.sum_sum_type]
    have hcl : (∑ k : C, A (.inl j) (.inl k)*u k)=S u-u j := by
      have h (k : C) : A (.inl j) (.inl k)*u k=u k-(if k=j then u k else 0) := by
        by_cases hk : k=j
        · subst k; simp [A,SimpleGraph.adjMatrix,splitGraph]
        · simp [A,SimpleGraph.adjMatrix,splitGraph,hk,Ne.symm hk]
      simp_rw [h]
      simp [S,Finset.sum_sub_distrib,Finset.sum_ite_eq']
    have hI (i : I) : A (.inl j) (.inr i)=p i j := by
      change (if p i j=1 then (1:ℝ) else 0)=p i j
      rcases hp i j with h|h <;> simp [h]
    change (∑ k : C,A (.inl j) (.inl k)*u k)+(∑ i : I,A (.inl j) (.inr i)*v i)=_
    rw [hcl]
    simp_rw [hI,mul_comm (p _ j)]
  have hind (i : I) : (A *ᵥ z) (.inr i) = D (p i) u := by
    change (∑ k,A (.inr i) k*z k) = _
    rw [Fintype.sum_sum_type]
    have hC (j : C) : A (.inr i) (.inl j)=p i j := by
      change (if p i j=1 then (1:ℝ) else 0)=p i j
      rcases hp i j with h|h <;> simp [h]
    have hI (j : I) : A (.inr i) (.inr j)=0 := by
      simp [A,SimpleGraph.adjMatrix,splitGraph]
    change (∑ j : C,A (.inr i) (.inl j)*u j)+(∑ j : I,A (.inr i) (.inr j)*v j)=_
    simp [hC,hI,D]
  have hxL (j : C) : (A *ᵥ z) (.inl j)=S u-u j+∑ i,v i*p i j := hclique j
  have hxR (i : I) : (A *ᵥ z) (.inr i)=D (p i) u := hind i
  unfold dotProduct
  rw [Fintype.sum_sum_type]
  change (∑ j,u j*(A *ᵥ z) (.inl j))+(∑ i,v i*(A *ᵥ z) (.inr i))=_
  simp_rw [hxL,hxR,mul_add,mul_sub]
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,adjValue]
  have h1 : (∑ j,u j*S u)=(S u)^2 := by rw [← Finset.sum_mul]; exact (pow_two _).symm
  have h2 : (∑ j,u j*(∑ i,v i*p i j))=(∑ i,v i*D (p i) u) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    unfold D
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [h1,h2]
  change (S u)^2-D u u+(∑ i,v i*D (p i) u)+(∑ i,v i*D (p i) u)=_
  ring

lemma mass_value (u : C → ℝ) (v : I → ℝ) :
    let z : C ⊕ I → ℝ := Sum.elim u v
    z ⬝ᵥ z=mass u v := by
  simp [dotProduct,mass,D,Fintype.sum_sum_type]


/-- The other inequality in a closed lower bracket, including a
trial value equal to the winning eigenvalue. -/
theorem one_mask_weak_lower (p : C → ℝ) (hp : ∀ j,p j=0 ∨ p j=1)
    (hd : 0<S p) (x δ : ℝ) (hx : 0<x) (hδ : 0<δ)
    (hEq : x+1=Fintype.card C+δ)
    (budget : x*(x+1) ≤ (Fintype.card I:ℝ)*(S p+(S p)^2/δ)) :
    ∃ (u : C → ℝ) (v : I → ℝ), u≠0 ∧ x*mass u v ≤ adjValue (fun _=>p) u v := by
  obtain ⟨z,hz,hpz⟩ := mask_dual (x+1) δ hδ hEq p hp
  let v : I → ℝ := fun _=>D p z/x
  have hpos : 0<D p z := by
    rw [hpz]
    exact add_pos_of_pos_of_nonneg hd (div_nonneg (sq_nonneg _) hδ.le)
  have h := complete_squares (fun _=>p) z v x hx
  have hv : ∀ i, x*v i-D p z=0 := by
    intro i
    dsimp [v]
    field_simp [hx.ne']
    ring
  have hs : (∑ i : I,(x*v i - D p z)^2)=0 := by simp [hv]
  have hconst : (∑ i : I,(D p z)^2)=(Fintype.card I:ℝ)*(D p z)^2 := by simp
  change x*(x*mass z v-adjValue (fun _=>p) z v)
    =x*(x+1)*B (x+1) z z-(∑ i : I,(D p z)^2)+∑ i,(x*v i-D p z)^2 at h
  rw [hs,hconst,hz] at h
  rw [← hpz] at budget
  have hn : x*(x*mass z v-adjValue (fun _=>p) z v)≤0 := by
    rw [h]
    nlinarith only [mul_le_mul_of_nonneg_right budget hpos.le]
  refine ⟨z,v,?_,sub_nonpos.mp (nonpos_of_mul_nonpos_right hn hx)⟩
  intro hzero
  rw [hzero] at hpos
  simp [D,Pi.zero_apply] at hpos

end
end PineappleSchur

namespace Pineapple
open scoped BigOperators Matrix
noncomputable section

lemma degree_profile_sums {L a : ℕ} (d : Fin L → ℕ)
    (hd : ∀ i,1≤d i ∧ d i≤a) :
    (∑ i,(d i:ℝ))=(L:ℝ)+degreeExcess (List.ofFn d) ∧
    (∑ i,((d i:ℝ)-1)*((a:ℝ)-d i))=degreeGap a (List.ofFn d) := by
  have hcup (i : Fin L) : (((d i-1 : ℕ)):ℝ)=(d i:ℝ)-1 :=
    Nat.cast_sub ((hd i).1)
  have hcdn (i : Fin L) : (((a-d i : ℕ)):ℝ)=(a:ℝ)-d i :=
    Nat.cast_sub ((hd i).2)
  constructor
  · unfold degreeExcess
    rw [List.map_ofFn,List.sum_ofFn,Nat.cast_sum]
    simp only [Function.comp_apply,hcup,Finset.sum_sub_distrib,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
    ring
  · unfold degreeGap
    rw [List.map_ofFn,List.sum_ofFn,Nat.cast_sum]
    simp only [Function.comp_apply,Nat.cast_mul,hcup,hcdn]

lemma profile_from_tail {a L : ℕ} (n a0 : ℝ) (hs : n=(a:ℝ)+1+(L:ℝ))
    (ha : 1≤a) (p : Fin L → Fin (a+1) → ℝ)
    (hp : ∀ i j,p i j=0 ∨ p i j=1)
    (d : Fin L → ℕ) (hd : ∀ i,1≤d i ∧ d i≤a)
    (hdegree : ∀ i,PineappleSchur.S (p i)=d i)
    (hδ : 0<comparisonGap n a0 a (degreeExcess (List.ofFn d)))
    (hmargin : 0<traceComparison n a0 a (degreeExcess (List.ofFn d))+
      degreeGap a (List.ofFn d)/((a:ℝ)+comparisonGap n a0 a (degreeExcess (List.ofFn d))+1)) :
    let x := (a:ℝ)+comparisonGap n a0 a (degreeExcess (List.ofFn d))
    ∀ u v, u≠0 ∨ v≠0 → PineappleSchur.adjValue p u v < x*PineappleSchur.mass u v := by
  intro x
  let t : ℝ := degreeExcess (List.ofFn d)
  let E : ℝ := degreeGap a (List.ofFn d)
  have hxa : 0<x-(a:ℝ) := by dsimp [x]; linarith
  have hax : 0<(a:ℝ) := by exact_mod_cast (show 0<a by omega)
  have hx : 0<x := by linarith
  have hEquiv :
      x*(x-(a:ℝ))-((L:ℝ)+t)+((L:ℝ)*a+E)/(x+1)
        = traceComparison n a0 a t+E/(x+1) := by
    unfold traceComparison
    have hne : x+1≠0 := by linarith
    have hz : n-(a:ℝ)-1=L := by linarith
    rw [hz]
    change x*(x-(a:ℝ))-((L:ℝ)+t)+((L:ℝ)*a+E)/(x+1)
      = x*comparisonGap n a0 a t-t-(L:ℝ)*(comparisonGap n a0 a t+1)/(x+1)+E/(x+1)
    have hx' : comparisonGap n a0 a t=x-a := by dsimp [x,t]; ring
    rw [hx']
    field_simp [hne]
    ring
  apply PineappleSchur.profile_spectral_upper p hp (fun i=>by
    rw [hdegree]
    exact_mod_cast (show 0<d i by have h:=hd i; omega)) a x hx hxa (by simp)
  obtain ⟨hsum1,hsum2⟩ := degree_profile_sums d hd
  simp only [hdegree,Fintype.card_fin]
  rw [hsum1,hsum2]
  change 0 < x*(x-(a:ℝ))-((L:ℝ)+t)+((L:ℝ)*a+E)/(x+1)
  rw [hEquiv]
  exact hmargin

theorem even_tail_spectral {m a L : ℕ} (hm : 128≤m) (ha : 1≤a)
    (hs : a+1+L=2*m) (p : Fin L → Fin (a+1) → ℝ)
    (hp : ∀ i j,p i j=0 ∨ p i j=1)
    (d : Fin L → ℕ) (hd : ∀ i,1≤d i ∧ d i≤a)
    (hdegree : ∀ i,PineappleSchur.S (p i)=d i)
    (hneq : a≠m ∨ 0<degreeExcess (List.ofFn d)) :
    let x := (a:ℝ)+comparisonGap (2*(m:ℝ)) m a (degreeExcess (List.ofFn d))
    ∀ u v, u≠0 ∨ v≠0 → PineappleSchur.adjValue p u v < x*PineappleSchur.mass u v := by
  have hm' : (128:ℝ)≤m := by exact_mod_cast hm
  have hs' : 2*(m:ℝ)=(a:ℝ)+1+(L:ℝ) := by exact_mod_cast hs.symm
  have hadd : 0≤(tailB (2*(m:ℝ)) m a+2*(degreeExcess (List.ofFn d):ℝ))/(2*(m:ℝ)) := by
    apply div_nonneg
    · linarith only [show 0≤tailB (2*(m:ℝ)) m a from even_nonnegative,
        show 0≤(degreeExcess (List.ofFn d):ℝ) by positivity]
    · linarith
  have hr := (rationalGap_estimate (n := 2*(m:ℝ)) (a0 := (m:ℝ))
    (by linarith) (by linarith) (by linarith)).1
  have hδ : 0<comparisonGap (2*(m:ℝ)) m a (degreeExcess (List.ofFn d)) :=
    add_pos_of_pos_of_nonneg hr hadd
  apply profile_from_tail (2*(m:ℝ)) m hs' ha p hp d hd hdegree hδ
  apply tail_even_degree_profiles m a hm ha
  · intro x hx
    rw [List.mem_ofFn] at hx
    obtain ⟨i,rfl⟩ := hx
    exact hd i
  · exact hneq

theorem odd_tail_spectral {m a L : ℕ} (hm : 128≤m) (ha : 1≤a)
    (hs : a+1+L=2*m+1) (p : Fin L → Fin (a+1) → ℝ)
    (hp : ∀ i j,p i j=0 ∨ p i j=1)
    (d : Fin L → ℕ) (hd : ∀ i,1≤d i ∧ d i≤a)
    (hdegree : ∀ i,PineappleSchur.S (p i)=d i)
    (hneq : a≠m+1 ∨ 0<degreeExcess (List.ofFn d)) :
    let x := (a:ℝ)+comparisonGap (2*(m:ℝ)+1) ((m:ℝ)+1) a (degreeExcess (List.ofFn d))
    ∀ u v, u≠0 ∨ v≠0 → PineappleSchur.adjValue p u v < x*PineappleSchur.mass u v := by
  have hm' : (128:ℝ)≤m := by exact_mod_cast hm
  have hs' : 2*(m:ℝ)+1=(a:ℝ)+1+(L:ℝ) := by exact_mod_cast hs.symm
  have hadd : 0≤(tailB (2*(m:ℝ)+1) ((m:ℝ)+1) a+2*(degreeExcess (List.ofFn d):ℝ))/(2*(m:ℝ)+1) := by
    apply div_nonneg
    · linarith only [show 0≤tailB (2*(m:ℝ)+1) ((m:ℝ)+1) a from odd_nonnegative,
        show 0≤(degreeExcess (List.ofFn d):ℝ) by positivity]
    · linarith
  have hr := (rationalGap_estimate (n := 2*(m:ℝ)+1) (a0 := ((m:ℝ)+1))
    (by linarith) (by linarith) (by linarith)).1
  have hδ : 0<comparisonGap (2*(m:ℝ)+1) ((m:ℝ)+1) a (degreeExcess (List.ofFn d)) :=
    add_pos_of_pos_of_nonneg hr hadd
  apply profile_from_tail (2*(m:ℝ)+1) ((m:ℝ)+1) hs' ha p hp d hd hdegree hδ
  apply tail_odd_degree_profiles m a hm ha
  · intro x hx
    rw [List.mem_ofFn] at hx
    obtain ⟨i,rfl⟩ := hx
    exact hd i
  · exact hneq

end
end Pineapple

namespace Pineapple
noncomputable section

lemma winner_rational_budget (n a0 : ℝ) (hn : 256≤n) (ha0 : n/2≤a0)
    (ha1 : a0≤n/2+1/2) :
    let r := rationalGap n a0
    let x := a0+r
    0<r ∧ 0<x ∧ x*(x+1)<(n-a0-1)*(1+1/r) := by
  let b := n/2
  let s := 4/n
  let L := n-a0-1
  let T := (a0+s)*(a0+1+s)
  have hn0 : 0<n := by linarith
  have hs0 : 0<s := by positivity
  have hb0 : 0≤b := by positivity
  have hL : 0<L := by dsimp [L]; linarith
  have hLb : L≤b := by dsimp [L,b]; linarith
  have hTs : b*(b+1)≤T := by
    apply mul_le_mul <;> dsimp [b] at *
    · linarith
    · linarith
    · linarith
    · linarith
  have hLo : n+2≤s*T := by
    have h := mul_le_mul_of_nonneg_left hTs hs0.le
    have he : s*(b*(b+1))=n+2 := by dsimp [s,b]; field_simp; ring
    rwa [he] at h
  have hHi : L*(1+s)≤n/2+2 := by
    have hh := mul_le_mul_of_nonneg_right hLb (by linarith : 0≤1+s)
    have he : b*(1+s)=n/2+2 := by dsimp [s,b]; field_simp; ring
    rwa [he] at hh
  have hLt : L<s*(T-L) := by nlinarith only [hn,hLo,hHi]
  have hpos : 0<T-L := by
    by_contra! h
    nlinarith only [hL,hLt,mul_nonpos_of_nonneg_of_nonpos hs0.le h]
  let r := rationalGap n a0
  let x := a0+r
  have hr : r=L/(T-L) := rfl
  have hr0 : 0<r := by rw [hr]; positivity
  have hxs : 0<x := by dsimp [x]; linarith
  have hrs : r<s := by
    rw [hr]
    exact (div_lt_iff₀ hpos).mpr hLt
  have hsingle : L*(1+1/r)=T := by
    rw [hr]
    field_simp [hpos.ne',hL.ne']
    ring
  change 0<r ∧ 0<x ∧ x*(x+1)<L*(1+1/r)
  rw [hsingle]
  refine ⟨hr0,hxs,?_⟩
  have hOne : x+1<a0+1+s := by dsimp [x]; linarith
  have hTwo : x<a0+s := by dsimp [x]; linarith
  exact mul_lt_mul'' hTwo hOne hxs.le (by linarith)

open scoped BigOperators Matrix
def centerMask (a : ℕ) (i : Fin (a+1)) : ℝ := if i=0 then 1 else 0

lemma centerMask_bits (a : ℕ) (i : Fin (a+1)) : centerMask a i=0 ∨ centerMask a i=1 := by
  unfold centerMask
  split <;> simp

lemma centerMask_degree (a : ℕ) : PineappleSchur.S (centerMask a)=1 := by
  unfold PineappleSchur.S centerMask
  rw [Finset.sum_ite_eq']
  simp

theorem winner_rayleigh_lower (n a L : ℕ) (hn : 256≤n) (hs : n=a+1+L)
    (ha0 : (n:ℝ)/2≤a) (ha1 : (a:ℝ)≤(n:ℝ)/2+1/2) :
    let x := (a:ℝ)+rationalGap n a
    ∃ (u : Fin (a+1) → ℝ) (v : Fin L → ℝ),
      x*PineappleSchur.mass u v < PineappleSchur.adjValue (fun _=>centerMask a) u v := by
  obtain ⟨hr,hx,hbudget⟩ := winner_rational_budget n a (by exact_mod_cast hn) ha0 ha1
  dsimp only at hr hx hbudget ⊢
  apply PineappleSchur.one_mask_lower (centerMask a) (centerMask_bits a)
    (by rw [centerMask_degree]; norm_num) _ (rationalGap n a) hx hr
  · simp [Fintype.card_fin, Nat.cast_add]
    ring
  · have hl : (n:ℝ)=(a:ℝ)+1+(L:ℝ) := by exact_mod_cast hs
    have hnL : (n:ℝ)-(a:ℝ)-1=(L:ℝ) := by linarith
    rw [hnL] at hbudget
    rw [centerMask_degree]
    simpa using hbudget

end
end Pineapple

namespace Pineapple
open scoped Matrix
noncomputable section

def trialIrregularity (n a0 : ℝ) : ℝ :=
  a0+rationalGap n a0-(a0*(a0+1)+2*(n-a0-1))/n

def trialAverageDegree (n a t : ℝ) : ℝ :=
  (a*(a+1)+2*(n-a-1+t))/n

lemma trial_consistency (n a0 a t : ℝ) (hn : n≠0) :
    a+comparisonGap n a0 a t
      = trialIrregularity n a0+trialAverageDegree n a t := by
  unfold comparisonGap trialIrregularity trialAverageDegree tailB
  field_simp [hn]
  ring

lemma max_clique_tail_reindex {a L : ℕ} (p : Fin L → Fin (a+1) → ℝ)
    (hp : ∀ i j,p i j=0 ∨ p i j=1) (x : ℝ)
    (h : ∀ u v, u≠0 ∨ v≠0 → PineappleSchur.adjValue p u v < x*PineappleSchur.mass u v) :
    let _ : DecidableRel (PineappleSchur.splitGraph p).Adj := fun _ _=>Classical.propDecidable _
    ∀ z : Fin (a+1) ⊕ Fin L → ℝ, z≠0 →
      z ⬝ᵥ ((PineappleSchur.splitGraph p).adjMatrix ℝ *ᵥ z) < x*(z ⬝ᵥ z) := by
  intro _ z hz
  let u : Fin (a+1) → ℝ := fun i=>z (.inl i)
  let v : Fin L → ℝ := fun i=>z (.inr i)
  have hrel : Sum.elim u v=z := by funext j; cases j <;> rfl
  have hv : u≠0 ∨ v≠0 := by
    by_contra! hh
    exact hz (by rw [←hrel,hh.1,hh.2]; funext j; cases j <;> rfl)
  rw [←hrel,PineappleSchur.adjacency_value p hp u v,PineappleSchur.mass_value u v]
  exact h u v hv

theorem even_tail_actual_adjacency {m a L : ℕ} (hm : 128≤m) (ha : 1≤a)
    (hs : a+1+L=2*m) (p : Fin L → Fin (a+1) → ℝ)
    (hp : ∀ i j,p i j=0 ∨ p i j=1)
    (d : Fin L → ℕ) (hd : ∀ i,1≤d i ∧ d i≤a)
    (hdegree : ∀ i,PineappleSchur.S (p i)=d i)
    (hneq : a≠m ∨ 0<degreeExcess (List.ofFn d)) :
    let _ : DecidableRel (PineappleSchur.splitGraph p).Adj := fun _ _=>Classical.propDecidable _
    ∀ z : Fin (a+1) ⊕ Fin L → ℝ, z≠0 →
      z ⬝ᵥ ((PineappleSchur.splitGraph p).adjMatrix ℝ *ᵥ z)
        < (trialIrregularity (2*(m:ℝ)) m+
          trialAverageDegree (2*(m:ℝ)) a (degreeExcess (List.ofFn d)))*(z ⬝ᵥ z) := by
  have hm' : (128:ℝ)≤m := by exact_mod_cast hm
  rw [←trial_consistency _ _ _ _ (by linarith)]
  exact max_clique_tail_reindex p hp _ (even_tail_spectral hm ha hs p hp d hd hdegree hneq)

theorem odd_tail_actual_adjacency {m a L : ℕ} (hm : 128≤m) (ha : 1≤a)
    (hs : a+1+L=2*m+1) (p : Fin L → Fin (a+1) → ℝ)
    (hp : ∀ i j,p i j=0 ∨ p i j=1)
    (d : Fin L → ℕ) (hd : ∀ i,1≤d i ∧ d i≤a)
    (hdegree : ∀ i,PineappleSchur.S (p i)=d i)
    (hneq : a≠m+1 ∨ 0<degreeExcess (List.ofFn d)) :
    let _ : DecidableRel (PineappleSchur.splitGraph p).Adj := fun _ _=>Classical.propDecidable _
    ∀ z : Fin (a+1) ⊕ Fin L → ℝ, z≠0 →
      z ⬝ᵥ ((PineappleSchur.splitGraph p).adjMatrix ℝ *ᵥ z)
        < (trialIrregularity (2*(m:ℝ)+1) ((m:ℝ)+1)+
          trialAverageDegree (2*(m:ℝ)+1) a (degreeExcess (List.ofFn d)))*(z ⬝ᵥ z) := by
  have hm' : (128:ℝ)≤m := by exact_mod_cast hm
  rw [←trial_consistency _ _ _ _ (by linarith)]
  exact max_clique_tail_reindex p hp _ (odd_tail_spectral hm ha hs p hp d hd hdegree hneq)

theorem winner_actual_adjacency (n a L : ℕ) (hn : 256≤n) (hs : n=a+1+L)
    (ha0 : (n:ℝ)/2≤a) (ha1 : (a:ℝ)≤(n:ℝ)/2+1/2) :
    let p : Fin L → Fin (a+1) → ℝ := fun _=>centerMask a
    let _ : DecidableRel (PineappleSchur.splitGraph p).Adj := fun _ _=>Classical.propDecidable _
    ∃ z : Fin (a+1) ⊕ Fin L → ℝ,
      (trialIrregularity n a+trialAverageDegree n a 0)*(z ⬝ᵥ z)
        < z ⬝ᵥ ((PineappleSchur.splitGraph p).adjMatrix ℝ *ᵥ z) := by
  intro p _
  obtain ⟨u,v,h⟩ := winner_rayleigh_lower n a L hn hs ha0 ha1
  refine ⟨Sum.elim u v,?_⟩
  have hn0 : (n:ℝ)≠0 := by exact_mod_cast (show n≠0 by omega)
  rw [PineappleSchur.adjacency_value p (fun _=>centerMask_bits a) u v,
    PineappleSchur.mass_value u v,←trial_consistency _ _ _ _ hn0]
  unfold comparisonGap tailB
  simp
  exact h

end
end Pineapple

#print axioms PineappleSchur.profile_spectral_upper
#print axioms Pineapple.even_tail_actual_adjacency
#print axioms Pineapple.odd_tail_actual_adjacency
#print axioms Pineapple.winner_actual_adjacency

namespace Pineapple
open scoped BigOperators Matrix
noncomputable section

/-- For nested neighbourhoods, omitting a degree profile with zero excess
really omits only a pineapple, with the indicated number of clique vertices. -/
theorem sharp_profile_is_pineapple {a L : ℕ} (hL : 0<L)
    (p : Fin L → Fin (a+1) → ℝ)
    (hp : ∀ i j,p i j=0 ∨ p i j=1)
    (d : Fin L → ℕ) (hd : ∀ i,1≤d i)
    (hdegree : ∀ i,PineappleSchur.S (p i)=d i)
    (nested : ∀ i j, (∀ k,p i k=1 → p j k=1) ∨ (∀ k,p j k=1 → p i k=1))
    (hex : degreeExcess (List.ofFn d)=0) :
    ∃ c : Fin (a+1), ∀ i j,p i j=if j=c then 1 else 0 := by
  classical
  have hone (i : Fin L) : d i=1 := by
    unfold degreeExcess at hex
    rw [List.map_ofFn,List.sum_ofFn] at hex
    have hex' : (∑ i : Fin L,(d i-1))=0 := by simpa only [Function.comp_apply] using hex
    have h := Finset.single_le_sum (f := fun i=>d i-1) (s:=Finset.univ)
      (fun j _=>Nat.zero_le _) (Finset.mem_univ i)
    rw [hex'] at h
    have hi := hd i
    omega
  let U (i : Fin L) : Finset (Fin (a+1)) := Finset.univ.filter (fun j=>p i j=1)
  have hu (i : Fin L) : (U i).card=1 := by
    have h := PineappleSchur.mask_degree (p i) (hp i)
    rw [hdegree i,hone i] at h
    exact_mod_cast h.symm
  let i₀ : Fin L := ⟨0,hL⟩
  obtain ⟨c,hc⟩ := Finset.card_eq_one.mp (hu i₀)
  have he (i : Fin L) : U i=U i₀ := by
    rcases nested i i₀ with h|h
    · apply Finset.eq_of_subset_of_card_le
      · simpa [U,Finset.subset_iff] using h
      · simp only [hu,le_refl]
    · symm
      apply Finset.eq_of_subset_of_card_le
      · simpa [U,Finset.subset_iff] using h
      · simp only [hu,le_refl]
  refine ⟨c,fun i j=>?_⟩
  have hiff : p i j=1 ↔ j=c := by
    have hh : j∈U i ↔ j=c := by rw [he i,hc,Finset.mem_singleton]
    simpa [U] using hh
  rcases hp i j with h|h
  · have hnc : j≠c := by
      intro heq
      have hz := hiff.mpr heq
      linarith
    simp [h,hnc]
  · rw [ite_eq_left (hiff.mp h),h]

lemma split_ordered_edges {a L : ℕ} (p : Fin L → Fin (a+1) → ℝ)
    (hp : ∀ i j,p i j=0 ∨ p i j=1) :
    let _ : DecidableRel (PineappleSchur.splitGraph p).Adj := fun _ _=>Classical.propDecidable _
    (∑ i, ∑ j, (PineappleSchur.splitGraph p).adjMatrix ℝ i j)
      =(a:ℝ)*(a+1)+2*∑ i,PineappleSchur.S (p i) := by
  intro inst
  have H := PineappleSchur.adjacency_value p hp (fun _=>1) (fun _=>1)
  dsimp only at H
  have hconst : (Sum.elim (fun (_:Fin (a+1))=>(1:ℝ)) (fun (_:Fin L)=>1)) = fun _=>1 := by
    funext i
    cases i <;> rfl
  rw [hconst] at H
  simpa [dotProduct,Matrix.mulVec,PineappleSchur.adjValue,PineappleSchur.S,PineappleSchur.D,Nat.cast_add,
    show ((a:ℝ)+1)^2-((a:ℝ)+1)=(a:ℝ)*(a+1) by ring] using H

end
end Pineapple

#print axioms Pineapple.sharp_profile_is_pineapple
#print axioms Pineapple.split_ordered_edges

namespace PineappleStepwise

def Stepwise {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∀ i j k l : Fin n, i.val < j.val → G.Adj i j →
    k.val < l.val → k.val ≤ i.val → l.val ≤ j.val → G.Adj k l

/-- The adjacency pattern (1.1) in Brualdi–Solheid's Theorem 2.1
gives the maximum-clique prefix and nested outside profiles. -/
theorem stepwise_prefix {n : ℕ} (hn : 2≤n) (G : SimpleGraph (Fin n))
    (hstep : Stepwise G) (hNoIso : ∀ i,∃ j,G.Adj i j) :
    ∃ q : ℕ, 2≤q ∧ q≤n ∧
      (∀ i j : Fin n, i.val<q → j.val<q → i≠j → G.Adj i j) ∧
      (∀ i j : Fin n, q ≤ i.val → q ≤ j.val → (¬ G.Adj i j)) ∧
      (∀ i j : Fin n, i.val+1=q → q ≤ j.val → (¬ G.Adj i j)) ∧
      (∀ i j : Fin n, i.val=0 → 0<j.val → G.Adj i j) ∧
      (∀ i j k : Fin n, i.val<q → q≤j.val → j.val≤k.val →
        G.Adj i k → G.Adj i j) := by
  classical
  let x₀ : Fin n := ⟨0,by omega⟩
  let x₁ : Fin n := ⟨1,by omega⟩
  let last : Fin n := ⟨n-1,by omega⟩
  obtain ⟨y,hy⟩ := hNoIso last
  have hyne : y.val≠last.val := by
    intro he
    have heq : y=last := Fin.ext he
    exact G.loopless.irrefl last (heq ▸ hy)
  have hyl : y.val < last.val := by dsimp [last] at *; omega
  have hUniversal (i j : Fin n) (hi : i.val=0) (hj : 0<j.val) : G.Adj i j :=
    hstep y last i j hyl hy.symm (by omega) (by omega) (by dsimp [last]; omega)
  let P : ℕ → Prop := fun q=> ∃ i j : Fin n, i.val+2=q ∧ j.val+1=q ∧ G.Adj i j
  let S : Finset ℕ := (Finset.range (n+1)).filter P
  have hS : S.Nonempty := ⟨2,by
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_range.mpr (by omega),x₀,x₁,rfl,rfl,hUniversal x₀ x₁ rfl (by change 0<(1:ℕ); omega)⟩⟩
  let q := S.max' hS
  have hqmem := Finset.mem_filter.mp (S.max'_mem hS)
  obtain ⟨i₀,j₀,hi₀,hj₀,hij⟩ := hqmem.2
  have hq₂ : 2≤q := by change i₀.val+2=q at hi₀; omega
  have hq_n : q≤n := by have hm:= Finset.mem_range.mp hqmem.1; omega
  have hqmax (r : ℕ) (hr : r≤n) (h : P r) : r≤q :=
    Finset.le_max' S r (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),h⟩)
  have q_last (i j : Fin n) (hi : i.val+1=q) (hj : q≤j.val) : ¬G.Adj i j := by
    intro h
    have hqn : q<n := by omega
    let z : Fin n := ⟨q,hqn⟩
    have hz : z.val=q := rfl
    have hedge := hstep i j i z (by omega) h (by omega) le_rfl (by omega)
    have hcontr := hqmax (q+1) (by omega) ⟨i,z,by omega,by omega,hedge⟩
    omega
  refine ⟨q,hq₂,hq_n,?_,?_,q_last,hUniversal,?_⟩
  · intro i j hi hj hne
    have hne' : i.val≠j.val := fun h=>hne (Fin.ext h)
    by_cases h : i.val<j.val
    · exact hstep i₀ j₀ i j (by omega) hij h (by omega) (by omega)
    · exact (hstep i₀ j₀ j i (by omega) hij (by omega) (by omega) (by omega)).symm
  · intro i j hi hj hh
    have hn' : q<n := by omega
    let z : Fin n := ⟨q-1,by omega⟩
    have hz : z.val+1=q := by dsimp [z]; omega
    have hneq : i.val≠j.val := fun he => G.loopless.irrefl i ((Fin.ext he) ▸ hh)
    by_cases h : i.val<j.val
    · exact q_last z j hz hj (hstep i j z j h hh (by omega) (by omega) le_rfl)
    · exact q_last z i hz hi (hstep j i z i (by omega) hh.symm (by omega) (by omega) le_rfl)
  · intro i j k hi hj hjk h
    exact hstep i k i j (by omega) h (by omega) le_rfl hjk

#print axioms stepwise_prefix

end PineappleStepwise

namespace PineappleStepwise
open scoped BigOperators
noncomputable section

theorem stepwise_reindex {n : ℕ} (hn : 2≤n) (G : SimpleGraph (Fin n)) (hG : G.Connected)
    (hstep : Stepwise G) :
    ∃ (a L : ℕ) (e : (Fin (a+1) ⊕ Fin L) ≃ Fin n)
      (p : Fin L → Fin (a+1) → ℝ) (d : Fin L → ℕ),
      1≤a ∧ a+1+L=n ∧
      (∀ i j,p i j=0 ∨ p i j=1) ∧ (∀ i,1≤d i ∧ d i≤a) ∧
      (∀ i,PineappleSchur.S (p i)=d i) ∧
      (∀ i j k,p j k=1 → i.val≤j.val → p i k=1) ∧
      (∀ i j k,p i k=1 → j.val≤k.val → p i j=1) ∧
      (∀ i j,G.Adj (e i) (e j) ↔ (PineappleSchur.splitGraph p).Adj i j) := by
  classical
  have hNoIso (i : Fin n) : ∃ j,G.Adj i j := by
    have : Nontrivial (Fin n) := ⟨⟨⟨0,by omega⟩,⟨1,by omega⟩,by
      intro h
      have h' := congrArg Fin.val h
      change (0:ℕ)=1 at h'
      omega⟩⟩
    by_contra! H
    exact (hG.preconnected.not_isIsolated i) H
  obtain ⟨q,hq2,hqn,hcl,hin,hbound,hu,hnest⟩ := stepwise_prefix hn G hstep hNoIso
  let a := q-1
  let L := n-q
  have ha : 1≤a := by dsimp [a]; omega
  have hq : a+1=q := by dsimp [a]; omega
  have hsize : a+1+L=n := by dsimp [L]; omega
  let e : (Fin (a+1) ⊕ Fin L) ≃ Fin n :=
    finSumFinEquiv.trans (finCongr hsize)
  have eL (j : Fin (a+1)) : (e (.inl j)).val=j.val := by simp [e,finSumFinEquiv_apply_left]
  have eR (i : Fin L) : (e (.inr i)).val=q+i.val := by simp [e,finSumFinEquiv_apply_right,hq]
  let p (i : Fin L) (j : Fin (a+1)) : ℝ := if G.Adj (e (.inl j)) (e (.inr i)) then 1 else 0
  have hp (i : Fin L) (j : Fin (a+1)) : p i j=0 ∨ p i j=1 := by
    dsimp [p]; split <;> simp
  have hpiff (i : Fin L) (j : Fin (a+1)) : p i j=1 ↔ G.Adj (e (.inl j)) (e (.inr i)) := by
    by_cases h : G.Adj (e (.inl j)) (e (.inr i)) <;> simp [p,h]
  let X (i : Fin L) : Finset (Fin (a+1)) := Finset.univ.filter (fun j=>p i j=1)
  let d (i : Fin L) : ℕ := (X i).card
  have hd (i : Fin L) : 1≤d i ∧ d i≤a := by
    have hPos : (0 : Fin (a+1)) ∈ X i := by
      simp only [X,Finset.mem_filter,Finset.mem_univ,true_and,hpiff]
      apply hu
      · simp [eL]
      · rw [eR]; omega
    have hlast : (⟨a,by omega⟩ : Fin (a+1)) ∉ X i := by
      simp only [X,Finset.mem_filter,Finset.mem_univ,true_and,hpiff]
      apply hbound
      · rw [eL]; exact hq
      · rw [eR]; omega
    refine ⟨Finset.card_pos.mpr ⟨0,hPos⟩,?_⟩
    let last : Fin (a+1) := ⟨a,by omega⟩
    have hle : X i ⊆ Finset.univ.erase last := by
      intro j hj
      refine Finset.mem_erase.mpr ⟨?_,Finset.mem_univ _⟩
      intro h
      apply hlast
      change last ∈ X i
      rwa [←h]
    simpa [d] using Finset.card_le_card hle
  refine ⟨a,L,e,p,d,ha,hsize,hp,hd,fun i=>PineappleSchur.mask_degree (p i) (hp i),?_,?_,?_⟩
  · intro i j k h hi
    apply (hpiff i k).mpr
    apply hnest (e (.inl k)) _ (e (.inr j))
    · rw [eL]; omega
    · rw [eR]; omega
    · simp only [eR]; omega
    · exact (hpiff j k).mp h
  · intro i j k h hi
    apply (hpiff i j).mpr
    apply hstep (e (.inl k)) (e (.inr i)) _ _
    · rw [eL,eR]; omega
    · exact (hpiff i k).mp h
    · rw [eL,eR]; omega
    · rw [eL,eL]; exact hi
    · exact le_rfl
  · intro i j
    cases i with
    | inl i =>
        cases j with
        | inl j =>
            change G.Adj (e (.inl i)) (e (.inl j)) ↔ i≠j
            constructor
            · intro h rfl
              exact G.loopless.irrefl _ h
            · intro h
              apply hcl
              · rw [eL]; omega
              · rw [eL]; omega
              · exact fun hh=>h (Sum.inl.inj (e.injective hh))
        | inr j => exact (hpiff j i).symm
    | inr i =>
        cases j with
        | inl j =>
            change G.Adj (e (.inr i)) (e (.inl j)) ↔ p i j=1
            exact ⟨fun h=>(hpiff i j).mpr h.symm,fun h=>((hpiff i j).mp h).symm⟩
        | inr j =>
            change G.Adj (e (.inr i)) (e (.inr j)) ↔ False
            constructor
            · apply hin <;> rw [eR] <;> omega
            · exact False.elim

end

#print axioms stepwise_reindex

end PineappleStepwise

namespace PineappleStepwise
open scoped BigOperators

/-- The individual neighbourhood of each later vertex is determined by
its degree, including for the two matrices in the finite residual case. -/
theorem prefix_mask {q : ℕ} (p : Fin q → ℝ)
    (hp : ∀ i,p i=0 ∨ p i=1) (below : ∀ i j,p j=1 → i.val≤j.val → p i=1)
    (d : ℕ) (hd : PineappleSchur.S p=d) (j : Fin q) :
    p j=if j.val<d then 1 else 0 := by
  classical
  let X := Finset.univ.filter (fun i : Fin q=>p i=1)
  have hcard : X.card=d := by
    have hh := PineappleSchur.mask_degree p hp
    change PineappleSchur.S p=(X.card:ℝ) at hh
    rw [hd] at hh
    exact_mod_cast hh.symm
  rcases hp j with h|h
  · have hsub : X ⊆ Finset.Iio j := by
      intro i hi
      apply Finset.mem_Iio.mpr
      by_contra! hh
      have hpi : p i=1 := (Finset.mem_filter.mp hi).2
      have hpj := below j i hpi hh
      linarith
    have hcap := Finset.card_le_card hsub
    rw [hcard,Fin.card_Iio] at hcap
    rw [ite_eq_right (not_lt_of_ge hcap),h]
  · have hsub : Finset.Iic j ⊆ X := by
      intro i hi
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
      exact below i j h (show i≤j from Finset.mem_Iic.mp hi)
    have hcap := Finset.card_le_card hsub
    rw [hcard,Fin.card_Iic] at hcap
    rw [ite_eq_left (by omega : j.val<d),h]

#print axioms prefix_mask

end PineappleStepwise
