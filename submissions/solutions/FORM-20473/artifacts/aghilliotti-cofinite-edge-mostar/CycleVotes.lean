import Init.Omega

namespace EdgeMostar

def oddVote (H w : Int) : Int :=
  if w = 0 then 0 else if w < H then -1 else 1

def evenVote (H w : Int) : Int :=
  if w = 0 ∨ w = H then 0 else if w < H then -1 else 1

def rotate (N g w : Int) : Int :=
  if w + g < N then w + g else w + g - N

/-- An antipodal pair of copies has exactly zero combined vote on an even cycle. -/
theorem evenAntipodal (H w : Int) (hH : 1 < H) (hw0 : 0 ≤ w) (hw1 : w < 2 * H) :
    evenVote H w + evenVote H (rotate (2 * H) H w) = 0 := by
  unfold evenVote rotate
  split <;> simp_all
  all_goals repeat split <;> omega

/-- On an odd cycle the shifted copy votes only on the two occupied slots. -/
theorem oddAdjacentAntipodal (H w : Int) (hH : 1 < H) (hw0 : 0 ≤ w) (hw1 : w < 2 * H - 1) :
    oddVote H w + oddVote H (rotate (2 * H - 1) (H - 1) w) =
      (if w = 0 then -1 else if w = H then 1 else 0) := by
  unfold oddVote rotate
  repeat split <;> omega

theorem spokeNonnegative (s t : Int) (s0 : -1 ≤ s) (s1 : s ≤ 1)
    (t0 : -1 ≤ t) (t1 : t ≤ 1) : 0 ≤ 2 + s + t := by omega

/-- With slot multiplicities p and p+1 the opposite pair removes odd weight
    from the even total edge count in the odd-c triangle construction. -/
theorem oddTriangleVotes (L p : Int) :
    (2 * L + 4 * p - p - (p + 1) + 2 * (p - 1)) % 2 = 1 := by omega

theorem evenChordVotes (L p : Int) :
    (2 * L + 4 * p) % 2 = 0 := by omega

theorem evenRankEvenIndex (L r : Nat) : (2 * L + 16 * r) % 2 = 0 := by omega

theorem evenRankOddIndex (L r : Nat) (hL : 4 ≤ L) :
    (2 * L + 16 * r - 3) % 2 = 1 := by omega

def connectorEdgeDistance (L i d0 d1 : Int) : Int :=
  min (i + d0) (2 * L - i - 1 + d1)

/-- The native route wins on the connector bulk. The input inequality is the
    triangle inequality for the two ports at distance two. -/
theorem nativeRoute (L i d0 d1 : Int) (hi : i ≤ L - 2) (h : d0 ≤ d1 + 2) :
    connectorEdgeDistance L i d0 d1 = i + d0 := by
  unfold connectorEdgeDistance
  omega

/-- At each remaining terminal slot the common linear part cancels in votes. -/
theorem fixedTerminalCorrection (L j d0 d1 : Int) :
    connectorEdgeDistance L (L - j) d0 d1 = L + min (d0 - j) (d1 + j - 1) := by
  unfold connectorEdgeDistance
  omega

def absZ (x : Int) := max x (-x)

/-- Once the connector length exceeds the fixed correction, each exceptional
    triangle edge adds one to the eventual absolute index per unit of length. -/
theorem eventualAbsoluteStep (L b s : Int) (hL : absZ b ≤ L)
    (hs : s = -1 ∨ s = 0 ∨ s = 1) :
    absZ (s * (L + 1) + b) - absZ (s * L + b) = absZ s := by
  unfold absZ at hL ⊢
  rcases hs with hs | hs | hs <;> subst s
  · simp only [Int.neg_mul, Int.one_mul]
    omega
  · simp
  · simp only [Int.one_mul]
    omega

end EdgeMostar
