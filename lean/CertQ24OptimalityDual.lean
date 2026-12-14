/-
  CertQ24OptimalityDual.lean
  100% Pure Constructive Lean 4.36.0 Formalization (ZERO Mathlib, ZERO Classical.choice,
  ZERO sorry, ZERO native_decide / Lean.ofReduceBool!) of Exact Dual Optimality:

      alpha(Q_24^{boxtimes 2}) <= 10

  Combined with W_10 (|W_10| = 10) in CertBarC7WorldRecord.lean, this formally proves
  alpha(Q_24^{boxtimes 2}) = 10 EXACTLY!

  Method (Zero-Fraction Pure-Integer Lovasz SOS Certificate):
    - Exact 24x24 symmetric integer matrix M_int with M_ii = 330 and M_ij = 0 on non-edges of Q_24.
    - Exact 24x24 integer Cholesky factor R_int (scale S = 200) such that
        E_int := 40000 * (M_int - 100 * J) - R_int * R_int^T
      is symmetric and strictly diagonally dominant (min margin = +24,000 > 0).
    - Explicit rank-1 sum-of-squares decomposition of 80000 * (M_int - 100 * J) yields
      Kronecker PSD: (M_int otimes M_int) - 10000 * (J otimes J) >= 0.
    - Evaluating on the indicator of ANY independent set S of size M in Q_24^2 gives:
        10000 * M^2 <= 330^2 * M = 108900 * M  ==>  M <= 10!
-/

namespace CertQ24OptimalityDual

def barC7NonAdj1 (a b : Fin 7) : Bool :=
  let d := (a.val + 7 - b.val) % 7
  d == 1 || d == 6

def pairNonAdj (p q : Fin 7 × Fin 7) : Bool :=
  barC7NonAdj1 p.1 q.1 || barC7NonAdj1 p.2 q.2

def q24Pts (i : Fin 24) : Fin 7 × Fin 7 :=
  match i.val with
  | 0 => (0, 1)
  | 1 => (0, 6)
  | 2 => (1, 0)
  | 3 => (1, 1)
  | 4 => (1, 2)
  | 5 => (1, 3)
  | 6 => (1, 4)
  | 7 => (1, 5)
  | 8 => (1, 6)
  | 9 => (2, 1)
  | 10 => (2, 6)
  | 11 => (3, 1)
  | 12 => (3, 6)
  | 13 => (4, 1)
  | 14 => (4, 6)
  | 15 => (5, 1)
  | 16 => (5, 6)
  | 17 => (6, 0)
  | 18 => (6, 1)
  | 19 => (6, 2)
  | 20 => (6, 3)
  | 21 => (6, 4)
  | 22 => (6, 5)
  | 23 => (6, 6)
  | _ => (0, 1)

def M_intRow (i : Fin 24) : Array Int :=
  match i.val with
  | 0 => #[330, 326, 0, 0, 0, 0, 0, 0, 0, 260, 260, 108, 108, 108, 108, 260, 260, 0, 0, 0, 0, 0, 0, 0]
  | 1 => #[326, 330, 0, 0, 0, 0, 0, 0, 0, 260, 260, 108, 108, 108, 108, 260, 260, 0, 0, 0, 0, 0, 0, 0]
  | 2 => #[0, 0, 330, 0, 260, 108, 108, 260, 0, 0, 0, 0, 0, 0, 0, 0, 0, 326, 0, 260, 108, 108, 260, 0]
  | 3 => #[0, 0, 0, 330, 0, 257, 125, 105, 260, 0, 0, 257, 218, 125, 91, 105, 104, 0, 260, 0, 218, 91, 104, 205]
  | 4 => #[0, 0, 260, 0, 330, 0, 243, 131, 105, 0, 0, 0, 69, 0, 68, 0, 1, 260, 0, 326, 0, 243, 131, 104]
  | 5 => #[0, 0, 108, 257, 0, 330, 0, 243, 125, 0, 0, 199, 118, 118, 28, 69, 68, 108, 218, 0, 278, 0, 243, 91]
  | 6 => #[0, 0, 108, 125, 243, 0, 330, 0, 257, 0, 0, 118, 199, 28, 118, 68, 69, 108, 91, 243, 0, 278, 0, 218]
  | 7 => #[0, 0, 260, 105, 131, 243, 0, 330, 0, 0, 0, 69, 0, 68, 0, 1, 0, 260, 104, 131, 243, 0, 326, 0]
  | 8 => #[0, 0, 0, 260, 105, 125, 257, 0, 330, 0, 0, 218, 257, 91, 125, 104, 105, 0, 205, 104, 91, 218, 0, 260]
  | 9 => #[260, 260, 0, 0, 0, 0, 0, 0, 0, 330, 326, 0, 0, 243, 243, 131, 131, 0, 105, 0, 69, 68, 1, 104]
  | 10 => #[260, 260, 0, 0, 0, 0, 0, 0, 0, 326, 330, 0, 0, 243, 243, 131, 131, 0, 104, 1, 68, 69, 0, 105]
  | 11 => #[108, 108, 0, 257, 0, 199, 118, 69, 218, 0, 0, 330, 278, 0, 0, 243, 243, 0, 125, 0, 118, 28, 68, 91]
  | 12 => #[108, 108, 0, 218, 69, 118, 199, 0, 257, 0, 0, 278, 330, 0, 0, 243, 243, 0, 91, 68, 28, 118, 0, 125]
  | 13 => #[108, 108, 0, 125, 0, 118, 28, 68, 91, 243, 243, 0, 0, 330, 278, 0, 0, 0, 257, 0, 199, 118, 69, 218]
  | 14 => #[108, 108, 0, 91, 68, 28, 118, 0, 125, 243, 243, 0, 0, 278, 330, 0, 0, 0, 218, 69, 118, 199, 0, 257]
  | 15 => #[260, 260, 0, 105, 0, 69, 68, 1, 104, 131, 131, 243, 243, 0, 0, 330, 326, 0, 0, 0, 0, 0, 0, 0]
  | 16 => #[260, 260, 0, 104, 1, 68, 69, 0, 105, 131, 131, 243, 243, 0, 0, 326, 330, 0, 0, 0, 0, 0, 0, 0]
  | 17 => #[0, 0, 326, 0, 260, 108, 108, 260, 0, 0, 0, 0, 0, 0, 0, 0, 0, 330, 0, 260, 108, 108, 260, 0]
  | 18 => #[0, 0, 0, 260, 0, 218, 91, 104, 205, 105, 104, 125, 91, 257, 218, 0, 0, 0, 330, 0, 257, 125, 105, 260]
  | 19 => #[0, 0, 260, 0, 326, 0, 243, 131, 104, 0, 1, 0, 68, 0, 69, 0, 0, 260, 0, 330, 0, 243, 131, 105]
  | 20 => #[0, 0, 108, 218, 0, 278, 0, 243, 91, 69, 68, 118, 28, 199, 118, 0, 0, 108, 257, 0, 330, 0, 243, 125]
  | 21 => #[0, 0, 108, 91, 243, 0, 278, 0, 218, 68, 69, 28, 118, 118, 199, 0, 0, 108, 125, 243, 0, 330, 0, 257]
  | 22 => #[0, 0, 260, 104, 131, 243, 0, 326, 0, 1, 0, 68, 0, 69, 0, 0, 0, 260, 105, 131, 243, 0, 330, 0]
  | 23 => #[0, 0, 0, 205, 104, 91, 218, 0, 260, 104, 105, 91, 125, 218, 257, 0, 0, 0, 260, 105, 125, 257, 0, 330]
  | _ => #[]

def M_int (i j : Fin 24) : Int := (M_intRow i).getD j.val 0

def R_intRow (i : Fin 24) : Array Int :=
  match i.val with
  | 0 => #[3025, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 1 => #[2988, 472, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 2 => #[-1322, -104, 2719, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 3 => #[-1322, -104, -2118, 1705, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 4 => #[-1322, -104, 1707, -1257, 1703, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 5 => #[-1322, -104, -529, 1994, -1379, 1111, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 6 => #[-1322, -104, -529, -1103, 2043, -921, 936, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 7 => #[-1322, -104, 1707, 1206, -1125, 817, -507, 913, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 8 => #[-1322, -104, -2118, 91, 1275, -273, 689, -270, 807, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 9 => #[2116, 166, -436, -1237, -1173, -510, -913, -346, -130, 568, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 10 => #[2116, 166, -436, -1237, -1173, -510, -913, -346, -130, 371, 430, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 11 => #[106, 8, -1419, 2003, 635, 209, 1295, 120, 74, -496, -227, 821, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 12 => #[106, 8, -1419, 1088, 1581, 108, 1517, -316, 248, -496, -227, -430, 699, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 13 => #[106, 8, -1419, -1094, -1652, 12, -1401, 26, -56, 552, 253, -781, -120, 490, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 14 => #[106, 8, -1419, -1892, -643, -545, -1243, -71, -229, 552, 253, 307, -728, -2, 490, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 15 => #[2116, 166, -436, 1226, 647, -189, 1240, -404, 124, -468, -214, 245, 466, -239, -191, 385, 0, 0, 0, 0, 0, 0, 0, 0]
  | 16 => #[2116, 166, -436, 1203, 653, -176, 1255, -413, 155, -468, -214, 269, 453, -189, -240, 104, 371, 0, 0, 0, 0, 0, 0, 0]
  | 17 => #[-1322, -104, 2678, -51, 4, 77, -16, 72, -45, -59, -27, 7, 12, -183, -184, -22, -17, 366, 0, 0, 0, 0, 0, 0]
  | 18 => #[-1322, -104, -2118, 91, -1192, 13, -740, 196, 40, 369, 76, -197, -217, 210, 101, -124, -47, -60, 766, 0, 0, 0, 0, 0]
  | 19 => #[-1322, -104, 1707, -1257, 1637, -82, 63, 27, -18, -95, 49, -74, -112, -106, 23, -60, -131, -45, -51, 376, 0, 0, 0, 0]
  | 20 => #[-1322, -104, -529, 1079, -2055, 85, -612, 953, -20, 140, -29, -26, -199, 280, -59, -89, 31, 12, 69, -243, 469, 0, 0, 0]
  | 21 => #[-1322, -104, -529, -1900, 1454, -220, -199, -930, -17, 70, 125, -156, -126, -60, 280, 6, -94, 12, -63, 167, -369, 340, 0, 0]
  | 22 => #[-1322, -104, 1707, 1183, -1143, 837, -477, 799, -27, -25, -104, -56, -122, 23, -106, -143, -22, -45, 41, -54, 106, -129, 334, 0]
  | 23 => #[-1322, -104, -2118, -1200, 298, -393, -485, -314, 32, 298, 230, -82, -281, 100, 210, -79, -107, -60, 79, 94, -66, 52, -70, 748]
  | _ => #[]

def R_int (i j : Fin 24) : Int := (R_intRow i).getD j.val 0

/-- Finite sum over Fin n into Int (pure constructive recursion, zero Mathlib). -/
def sumFin : (n : Nat) → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumFin n (fun i => f i.castSucc) + f ⟨n, Nat.lt_succ_self n⟩

def P_int (i j : Fin 24) : Int := M_int i j - 100

def E_int (i j : Fin 24) : Int :=
  40000 * P_int i j - sumFin 24 (fun k => R_int i k * R_int j k)

def offAbsSum (i : Fin 24) : Int :=
  sumFin 24 (fun j => if j = i then 0 else (Int.natAbs (E_int i j) : Int))

def sgnInt (z : Int) : Int :=
  if z < 0 then -1 else 1

/-! ### 1. Pure Kernel Verification of the 24x24 Integer Lovasz SOS Matrix -/

theorem hM_symm : ∀ i j : Fin 24, M_int i j = M_int j i := by decide

theorem hM_diag : ∀ i : Fin 24, M_int i i = 330 := by decide

theorem hM_nonadj : ∀ i j : Fin 24, i ≠ j → pairNonAdj (q24Pts i) (q24Pts j) = true → M_int i j = 0 := by
  decide

theorem hE_symm : ∀ i j : Fin 24, E_int i j = E_int j i := by decide

theorem hE_dd : ∀ i : Fin 24, offAbsSum i ≤ E_int i i := by decide

/-! ### 2. Elementary Constructive Int Summation Algebra -/

theorem sumFin_zero (n : Nat) : sumFin n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sumFin, ih]

theorem sumFin_add (n : Nat) (f g : Fin n → Int) :
    sumFin n (fun i => f i + g i) = sumFin n f + sumFin n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [sumFin, ih]
      omega

theorem sumFin_sub (n : Nat) (f g : Fin n → Int) :
    sumFin n (fun i => f i - g i) = sumFin n f - sumFin n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [sumFin, ih]
      omega

theorem sumFin_mul_left (n : Nat) (c : Int) (f : Fin n → Int) :
    sumFin n (fun i => c * f i) = c * sumFin n f := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
      simp only [sumFin, ih, Int.mul_add]

theorem sumFin_mul_right (n : Nat) (c : Int) (f : Fin n → Int) :
    sumFin n (fun i => f i * c) = sumFin n f * c := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
      simp only [sumFin, ih, Int.add_mul]

theorem sumFin_congr (n : Nat) (f g : Fin n → Int) (h : ∀ i, f i = g i) :
    sumFin n f = sumFin n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [sumFin, h]

theorem sumFin_nonneg (n : Nat) (f : Fin n → Int) (h : ∀ i, 0 ≤ f i) :
    0 ≤ sumFin n f := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ n ih =>
      simp only [sumFin]
      have h1 := ih (fun i => f i.castSucc) (fun i => h i.castSucc)
      have h2 := h ⟨n, Nat.lt_succ_self n⟩
      omega

theorem sumFin_comm (m n : Nat) (f : Fin m → Fin n → Int) :
    sumFin m (fun i => sumFin n (fun j => f i j)) =
    sumFin n (fun j => sumFin m (fun i => f i j)) := by
  induction m with
  | zero => simp [sumFin, sumFin_zero]
  | succ m ih =>
      simp only [sumFin]
      rw [ih (fun i j => f i.castSucc j), ← sumFin_add]

theorem sumFin_const (n : Nat) (c : Int) :
    sumFin n (fun _ => c) = (n : Int) * c := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
      simp only [sumFin, ih]
      have h1 : ((n + 1 : Nat) : Int) = (n : Int) + 1 := by omega
      rw [h1, Int.add_mul, Int.one_mul]

theorem sumFin_single (n : Nat) (k : Fin n) (v : Int) :
    sumFin n (fun i => if i = k then v else 0) = v := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
      simp only [sumFin]
      cases Nat.decEq k.val n with
      | isTrue hkn =>
        have hk : k = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hkn
        subst hk
        have hzero : sumFin n (fun i : Fin n => if i.castSucc = ⟨n, Nat.lt_succ_self n⟩ then v else 0) = 0 := by
          rw [sumFin_congr n _ (fun _ => 0)]
          · exact sumFin_zero n
          · intro i
            have hne : i.castSucc ≠ ⟨n, Nat.lt_succ_self n⟩ := by
              intro h; have := congrArg Fin.val h; simp at this; omega
            simp [hne]
        simp [hzero]
      | isFalse hkne =>
        have hklt : k.val < n := by omega
        let k' : Fin n := ⟨k.val, hklt⟩
        have hk_eq : k = k'.castSucc := Fin.ext rfl
        have hlast : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) ≠ k := by
          intro h; have := congrArg Fin.val h; exact hkne this.symm
        simp only [hlast, ↓reduceIte, Int.add_zero]
        have hcast : sumFin n (fun i : Fin n => if i.castSucc = k then v else 0) =
            sumFin n (fun i : Fin n => if i = k' then v else 0) := by
          apply sumFin_congr
          intro i
          rw [hk_eq]
          cases Decidable.em (i = k') with
          | inl h => subst h; simp
          | inr h =>
            have hne : i.castSucc ≠ k'.castSucc := by
              intro he
              have hv : i.castSucc.val = k'.castSucc.val := congrArg Fin.val he
              exact h (Fin.ext hv)
            simp [h, hne]
        rw [hcast, ih k']

theorem sq_nonneg_int (z : Int) : 0 ≤ z * z := by
  cases Int.le_total 0 z with
  | inl h => exact Int.mul_nonneg h h
  | inr h =>
      have h1 : 0 ≤ -z := by omega
      have h2 : (-z) * (-z) = z * z := Int.neg_mul_neg z z
      rw [← h2]
      exact Int.mul_nonneg h1 h1

/-! ### 3. Explicit Rank-1 Sum-of-Squares Decomposition of 80000 * P_int -/

/-- Exact rank-1 SOS weights for 2 * E_int indexed by (u, v) in Fin 24 x Fin 24. -/
def eWt (u v : Fin 24) : Int :=
  if u = v then 2 * (E_int u u - offAbsSum u) else (Int.natAbs (E_int u v) : Int)

/-- Exact rank-1 SOS basis vectors for 2 * E_int. -/
def eVec (u v i : Fin 24) : Int :=
  if u = v then (if i = u then 1 else 0)
  else (if i = u then 1 else 0) + (if i = v then sgnInt (E_int u v) else 0)

theorem eWt_nonneg (u v : Fin 24) : 0 ≤ eWt u v := by
  unfold eWt
  split
  · have h := hE_dd u; omega
  · exact Int.natCast_nonneg _

theorem sgn_mul_abs (z : Int) : (Int.natAbs z : Int) * sgnInt z = z := by
  unfold sgnInt
  split <;> omega

theorem sgn_sq (z : Int) : sgnInt z * sgnInt z = 1 := by
  unfold sgnInt
  split <;> rfl

/-- Exact algebraic identity: sum_{u,v} eWt(u,v) * eVec(u,v,a) * eVec(u,v,c) = 2 * E_int(a, c)!
    Proved purely algebraically (ZERO 24^4 decide blowup!) from hE_symm! -/
theorem e_sos_exact (a c : Fin 24) :
    sumFin 24 (fun u => sumFin 24 (fun v => eWt u v * eVec u v a * eVec u v c)) = 2 * E_int a c := by
  cases Decidable.em (a = c) with
  | inl hac =>
    subst hac
    -- Case a = c: split each (u, v) term!
    have hterm : ∀ u v : Fin 24,
        eWt u v * eVec u v a * eVec u v a =
        (if u = a ∧ v = a then 2 * (E_int a a - offAbsSum a) else 0) +
        (if u = a ∧ v ≠ a then (Int.natAbs (E_int a v) : Int) else 0) +
        (if u ≠ a ∧ v = a then (Int.natAbs (E_int u a) : Int) else 0) := by
      intro u v
      unfold eWt eVec
      cases Decidable.em (u = v) with
      | inl huv =>
        subst huv
        cases Decidable.em (u = a) with
        | inl hua => subst hua; simp
        | inr hua =>
          have hau : a ≠ u := fun h => hua h.symm
          simp [hua, hau]
      | inr huv =>
        cases Decidable.em (u = a) with
        | inl hua =>
          subst hua
          have hne : v ≠ u := fun h => huv h.symm
          simp [huv, hne]
        | inr hua =>
          have hau : a ≠ u := fun h => hua h.symm
          cases Decidable.em (v = a) with
          | inl hva =>
            subst hva
            simp only [huv, hau, ↓reduceIte, Int.zero_add, Int.mul_assoc, sgn_sq, Int.mul_one,
              false_and, Int.add_zero]
            simp [huv]
          | inr hva =>
            have hav : a ≠ v := fun h => hva h.symm
            simp [huv, hua, hau, hva, hav]
    have hsplit :
        sumFin 24 (fun u => sumFin 24 (fun v => eWt u v * eVec u v a * eVec u v a)) =
        sumFin 24 (fun u => sumFin 24 (fun v => if u = a ∧ v = a then 2 * (E_int a a - offAbsSum a) else 0)) +
        sumFin 24 (fun u => sumFin 24 (fun v => if u = a ∧ v ≠ a then (Int.natAbs (E_int a v) : Int) else 0)) +
        sumFin 24 (fun u => sumFin 24 (fun v => if u ≠ a ∧ v = a then (Int.natAbs (E_int u a) : Int) else 0)) := by
      simp only [← sumFin_add]
      apply sumFin_congr; intro u; apply sumFin_congr; intro v; exact hterm u v
    rw [hsplit]
    -- Part 1: diagonal term = 2 * (E_int a a - offAbsSum a)
    have hp1 : sumFin 24 (fun u => sumFin 24 (fun v => if u = a ∧ v = a then 2 * (E_int a a - offAbsSum a) else 0)) =
        2 * (E_int a a - offAbsSum a) := by
      have hi : ∀ u : Fin 24,
          sumFin 24 (fun v => if u = a ∧ v = a then 2 * (E_int a a - offAbsSum a) else 0) =
          if u = a then 2 * (E_int a a - offAbsSum a) else 0 := by
        intro u
        cases Decidable.em (u = a) with
        | inl h => subst h; simp [sumFin_single]
        | inr h => simp [h, sumFin_zero]
      rw [sumFin_congr 24 _ _ hi, sumFin_single]
    -- Part 2: row a off-diagonal = offAbsSum a
    have hp2 : sumFin 24 (fun u => sumFin 24 (fun v => if u = a ∧ v ≠ a then (Int.natAbs (E_int a v) : Int) else 0)) =
        offAbsSum a := by
      have hi : ∀ u : Fin 24,
          sumFin 24 (fun v => if u = a ∧ v ≠ a then (Int.natAbs (E_int a v) : Int) else 0) =
          if u = a then offAbsSum a else 0 := by
        intro u
        cases Decidable.em (u = a) with
        | inl h =>
          subst h
          simp only [↓reduceIte, true_and]
          unfold offAbsSum
          apply sumFin_congr; intro v
          cases Decidable.em (v = u) with
          | inl hv => simp [hv]
          | inr hv => simp [hv]
        | inr h => simp [h, sumFin_zero]
      rw [sumFin_congr 24 _ _ hi, sumFin_single]
    -- Part 3: col a off-diagonal = offAbsSum a (by hE_symm!)
    have hp3 : sumFin 24 (fun u => sumFin 24 (fun v => if u ≠ a ∧ v = a then (Int.natAbs (E_int u a) : Int) else 0)) =
        offAbsSum a := by
      rw [sumFin_comm]
      have hi : ∀ v : Fin 24,
          sumFin 24 (fun u => if u ≠ a ∧ v = a then (Int.natAbs (E_int u a) : Int) else 0) =
          if v = a then offAbsSum a else 0 := by
        intro v
        cases Decidable.em (v = a) with
        | inl h =>
          subst h
          simp only [↓reduceIte, and_true]
          unfold offAbsSum
          apply sumFin_congr; intro u
          cases Decidable.em (u = v) with
          | inl hu => simp [hu]
          | inr hu => simp [hu, hE_symm u v]
        | inr h => simp [h, sumFin_zero]
      rw [sumFin_congr 24 _ _ hi, sumFin_single]
    rw [hp1, hp2, hp3]
    omega
  | inr hne_ac =>
    -- Case a != c: only (u, v) = (a, c) and (u, v) = (c, a) are nonzero, each contributing E_int a c!
    have hca : c ≠ a := fun h => hne_ac h.symm
    have hterm : ∀ u v : Fin 24,
        eWt u v * eVec u v a * eVec u v c =
        (if u = a ∧ v = c then E_int a c else 0) +
        (if u = c ∧ v = a then E_int a c else 0) := by
      intro u v
      unfold eWt eVec
      cases Decidable.em (u = v) with
      | inl huv =>
        subst huv
        cases Decidable.em (u = a) with
        | inl hua => subst hua; simp [hne_ac, hca]
        | inr hua =>
          have hau : a ≠ u := fun h => hua h.symm
          simp [hua, hau]
      | inr huv =>
        cases Decidable.em (u = a) with
        | inl hua =>
          subst hua
          cases Decidable.em (v = c) with
          | inl hvc =>
            subst hvc
            simp only [hne_ac, hca, ↓reduceIte, Int.add_zero, Int.zero_add, Int.mul_one,
              sgn_mul_abs, false_and]
            simp
          | inr hvc =>
            have hcv : c ≠ v := fun h => hvc h.symm
            have hva : v ≠ u := fun h => huv h.symm
            simp [hne_ac, hca, hvc, hcv, hva]
        | inr hua =>
          have hau : a ≠ u := fun h => hua h.symm
          cases Decidable.em (u = c) with
          | inl huc =>
            subst huc
            cases Decidable.em (v = a) with
            | inl hva =>
              subst hva
              simp only [hca, hne_ac, ↓reduceIte, Int.zero_add, Int.add_zero, Int.mul_one,
                sgn_mul_abs, false_and]
              simp [hE_symm u v]
            | inr hva =>
              have hav : a ≠ v := fun h => hva h.symm
              simp [hca, hne_ac, hva, hav]
          | inr huc =>
            have hcu : c ≠ u := fun h => huc h.symm
            cases Decidable.em (v = a) with
            | inl hva =>
              subst hva
              simp [huv, hau, huc, hcu, hca]
            | inr hva =>
              have hav : a ≠ v := fun h => hva h.symm
              simp [huv, hua, hau, huc, hcu, hva, hav]
    have hsplit :
        sumFin 24 (fun u => sumFin 24 (fun v => eWt u v * eVec u v a * eVec u v c)) =
        sumFin 24 (fun u => sumFin 24 (fun v => if u = a ∧ v = c then E_int a c else 0)) +
        sumFin 24 (fun u => sumFin 24 (fun v => if u = c ∧ v = a then E_int a c else 0)) := by
      simp only [← sumFin_add]
      apply sumFin_congr; intro u; apply sumFin_congr; intro v; exact hterm u v
    rw [hsplit]
    have hp1 : sumFin 24 (fun u => sumFin 24 (fun v => if u = a ∧ v = c then E_int a c else 0)) = E_int a c := by
      have hi : ∀ u : Fin 24,
          sumFin 24 (fun v => if u = a ∧ v = c then E_int a c else 0) = if u = a then E_int a c else 0 := by
        intro u
        cases Decidable.em (u = a) with
        | inl h => subst h; simp [sumFin_single]
        | inr h => simp [h, sumFin_zero]
      rw [sumFin_congr 24 _ _ hi, sumFin_single]
    have hp2 : sumFin 24 (fun u => sumFin 24 (fun v => if u = c ∧ v = a then E_int a c else 0)) = E_int a c := by
      have hi : ∀ u : Fin 24,
          sumFin 24 (fun v => if u = c ∧ v = a then E_int a c else 0) = if u = c then E_int a c else 0 := by
        intro u
        cases Decidable.em (u = c) with
        | inl h => subst h; simp [sumFin_single]
        | inr h => simp [h, sumFin_zero]
      rw [sumFin_congr 24 _ _ hi, sumFin_single]
    rw [hp1, hp2]
    omega

/-- Unified 600-term explicit positive SOS factorization of 80000 * P_int(a, c):
    - indices 0..23:   2 * R_int(a, k) * R_int(c, k)
    - indices 24..599: eWt(u, v) * eVec(u, v, a) * eVec(u, v, c) -/
def pWt (t : Fin 600) : Int :=
  if h : t.val < 24 then 2
  else
    let idx := t.val - 24
    eWt ⟨idx / 24, by omega⟩ ⟨idx % 24, by omega⟩

def pVec (t : Fin 600) (a : Fin 24) : Int :=
  if h : t.val < 24 then R_int a ⟨t.val, h⟩
  else
    let idx := t.val - 24
    eVec ⟨idx / 24, by omega⟩ ⟨idx % 24, by omega⟩ a

theorem pWt_nonneg (t : Fin 600) : 0 ≤ pWt t := by
  unfold pWt
  split
  · decide
  · exact eWt_nonneg _ _

theorem sumFin_add_split (m n : Nat) (f : Fin (m + n) → Int) :
    sumFin (m + n) f =
    sumFin m (fun i => f ⟨i.val, by omega⟩) +
    sumFin n (fun j => f ⟨m + j.val, by omega⟩) := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
      show sumFin ((m + n) + 1) f = _
      simp only [sumFin]
      have hsub := ih (fun i => f i.castSucc)
      rw [hsub, Int.add_assoc]
      rfl

theorem sumFin_mul_24 (m : Nat) (f : Fin (m * 24) → Int) :
    sumFin (m * 24) f =
    sumFin m (fun u => sumFin 24 (fun v => f ⟨u.val * 24 + v.val, by omega⟩)) := by
  induction m with
  | zero => simp [sumFin]
  | succ m ih =>
      have hcast : ∀ (n1 n2 : Nat) (h : n1 = n2) (g : Fin n1 → Int),
          sumFin n1 g = sumFin n2 (fun i => g ⟨i.val, by omega⟩) := by
        intro n1 n2 h g; subst h; rfl
      have heq : (m + 1) * 24 = m * 24 + 24 := by omega
      rw [hcast ((m + 1) * 24) (m * 24 + 24) heq f, sumFin_add_split (m * 24) 24]
      change sumFin (m * 24) (fun i => f ⟨i.val, by omega⟩) + sumFin 24 (fun j => f ⟨m * 24 + j.val, by omega⟩) =
        sumFin m (fun u => sumFin 24 (fun v => f ⟨u.val * 24 + v.val, by omega⟩)) +
        sumFin 24 (fun v => f ⟨m * 24 + v.val, by omega⟩)
      rw [ih (fun i => f ⟨i.val, by omega⟩)]

theorem sumFin_600_split (f : Fin 600 → Int) :
    sumFin 600 f =
    sumFin 24 (fun k => f ⟨k.val, by omega⟩) +
    sumFin 24 (fun u => sumFin 24 (fun v => f ⟨24 + u.val * 24 + v.val, by omega⟩)) := by
  have h1 := sumFin_add_split 24 (24 * 24) f
  rw [h1, sumFin_mul_24 24]
  rfl

theorem p_sos_exact (a c : Fin 24) :
    sumFin 600 (fun t => pWt t * pVec t a * pVec t c) = 80000 * P_int a c := by
  rw [sumFin_600_split]
  have h1 : sumFin 24 (fun k : Fin 24 => pWt ⟨k.val, by omega⟩ * pVec ⟨k.val, by omega⟩ a * pVec ⟨k.val, by omega⟩ c) =
      2 * sumFin 24 (fun k => R_int a k * R_int c k) := by
    rw [← sumFin_mul_left]
    apply sumFin_congr
    intro k
    simp [pWt, pVec, k.isLt, Int.mul_assoc]
  have h2 : sumFin 24 (fun u : Fin 24 => sumFin 24 (fun v : Fin 24 =>
      pWt ⟨24 + u.val * 24 + v.val, by omega⟩ *
      pVec ⟨24 + u.val * 24 + v.val, by omega⟩ a *
      pVec ⟨24 + u.val * 24 + v.val, by omega⟩ c)) =
      2 * E_int a c := by
    rw [← e_sos_exact a c]
    apply sumFin_congr
    intro u
    apply sumFin_congr
    intro v
    have hnot : ¬ (24 + u.val * 24 + v.val < 24) := by omega
    have hdiv : (24 + u.val * 24 + v.val - 24) / 24 = u.val := by omega
    have hmod : (24 + u.val * 24 + v.val - 24) % 24 = v.val := by omega
    simp only [pWt, pVec, hnot, ↓reduceDIte]
    have hu : (⟨(24 + u.val * 24 + v.val - 24) / 24, by omega⟩ : Fin 24) = u := Fin.ext hdiv
    have hv : (⟨(24 + u.val * 24 + v.val - 24) % 24, by omega⟩ : Fin 24) = v := Fin.ext hmod
    rw [hu, hv]
  rw [h1, h2]
  unfold E_int
  omega

/-! ### 4. Kronecker PSD Theorem: (M_int otimes M_int) >= 10000 * (J otimes J) -/

theorem kron_sos_nonneg (m1 m2 : Nat) (w1 : Fin m1 → Int) (v1 : Fin m1 → Fin 24 → Int)
    (w2 : Fin m2 → Int) (v2 : Fin m2 → Fin 24 → Int)
    (hw1 : ∀ t, 0 ≤ w1 t) (hw2 : ∀ s, 0 ≤ w2 s) (X : Fin 24 → Fin 24 → Int) :
    0 ≤ sumFin 24 (fun a => sumFin 24 (fun b => sumFin 24 (fun c => sumFin 24 (fun d =>
      (sumFin m1 (fun t => w1 t * v1 t a * v1 t c)) *
      (sumFin m2 (fun s => w2 s * v2 s b * v2 s d)) *
      X a b * X c d)))) := by
  have hrew :
      sumFin 24 (fun a => sumFin 24 (fun b => sumFin 24 (fun c => sumFin 24 (fun d =>
        (sumFin m1 (fun t => w1 t * v1 t a * v1 t c)) *
        (sumFin m2 (fun s => w2 s * v2 s b * v2 s d)) *
        X a b * X c d)))) =
      sumFin m1 (fun t => sumFin m2 (fun s =>
        w1 t * w2 s *
        (sumFin 24 (fun a => sumFin 24 (fun b => v1 t a * v2 s b * X a b))) *
        (sumFin 24 (fun c => sumFin 24 (fun d => v1 t c * v2 s d * X c d))))) := by
    have hstep1 : ∀ t s,
        w1 t * w2 s *
        (sumFin 24 (fun a => sumFin 24 (fun b => v1 t a * v2 s b * X a b))) *
        (sumFin 24 (fun c => sumFin 24 (fun d => v1 t c * v2 s d * X c d))) =
        sumFin 24 (fun a => sumFin 24 (fun b => sumFin 24 (fun c => sumFin 24 (fun d =>
          (w1 t * v1 t a * v1 t c) * (w2 s * v2 s b * v2 s d) * X a b * X c d)))) := by
      intro t s
      rw [← sumFin_mul_left (c := w1 t * w2 s), ← sumFin_mul_right]
      apply sumFin_congr; intro a
      rw [← sumFin_mul_left (c := w1 t * w2 s), ← sumFin_mul_right]
      apply sumFin_congr; intro b
      rw [← sumFin_mul_left]
      apply sumFin_congr; intro c
      rw [← sumFin_mul_left]
      apply sumFin_congr; intro d
      simp only [Int.mul_left_comm, Int.mul_comm]
    have hstep2 : ∀ a b c d,
        (sumFin m1 (fun t => w1 t * v1 t a * v1 t c)) *
        (sumFin m2 (fun s => w2 s * v2 s b * v2 s d)) * X a b * X c d =
        sumFin m1 (fun t => sumFin m2 (fun s =>
          (w1 t * v1 t a * v1 t c) * (w2 s * v2 s b * v2 s d) * X a b * X c d)) := by
      intro a b c d
      rw [← sumFin_mul_right, ← sumFin_mul_right, ← sumFin_mul_right]
      apply sumFin_congr; intro t
      rw [← sumFin_mul_left, ← sumFin_mul_right, ← sumFin_mul_right]
    have pull : ∀ (k : Nat) (F : Fin 24 → Fin 24 → Fin 24 → Fin 24 → Fin k → Int),
        sumFin 24 (fun a => sumFin 24 (fun b => sumFin 24 (fun c => sumFin 24 (fun d => sumFin k (fun t => F a b c d t))))) =
        sumFin k (fun t => sumFin 24 (fun a => sumFin 24 (fun b => sumFin 24 (fun c => sumFin 24 (fun d => F a b c d t))))) := by
      intro k F
      conv => lhs; arg 2; intro a; arg 2; intro b; arg 2; intro c; rw [sumFin_comm]
      conv => lhs; arg 2; intro a; arg 2; intro b; rw [sumFin_comm]
      conv => lhs; arg 2; intro a; rw [sumFin_comm]
      rw [sumFin_comm]
    calc
      sumFin 24 (fun a => sumFin 24 (fun b => sumFin 24 (fun c => sumFin 24 (fun d =>
        (sumFin m1 (fun t => w1 t * v1 t a * v1 t c)) *
        (sumFin m2 (fun s => w2 s * v2 s b * v2 s d)) * X a b * X c d))))
          = sumFin 24 (fun a => sumFin 24 (fun b => sumFin 24 (fun c => sumFin 24 (fun d =>
              sumFin m1 (fun t => sumFin m2 (fun s =>
                (w1 t * v1 t a * v1 t c) * (w2 s * v2 s b * v2 s d) * X a b * X c d)))))) := by
            apply sumFin_congr; intro a; apply sumFin_congr; intro b
            apply sumFin_congr; intro c; apply sumFin_congr; intro d; exact hstep2 a b c d
      _ = sumFin m1 (fun t => sumFin m2 (fun s =>
            sumFin 24 (fun a => sumFin 24 (fun b => sumFin 24 (fun c => sumFin 24 (fun d =>
              (w1 t * v1 t a * v1 t c) * (w2 s * v2 s b * v2 s d) * X a b * X c d)))))) := by
            rw [pull m1]
            apply sumFin_congr; intro t
            exact pull m2 _
      _ = sumFin m1 (fun t => sumFin m2 (fun s =>
            w1 t * w2 s *
            (sumFin 24 (fun a => sumFin 24 (fun b => v1 t a * v2 s b * X a b))) *
            (sumFin 24 (fun c => sumFin 24 (fun d => v1 t c * v2 s d * X c d))))) := by
            apply sumFin_congr; intro t; apply sumFin_congr; intro s; exact (hstep1 t s).symm
  rw [hrew]
  apply sumFin_nonneg; intro t
  apply sumFin_nonneg; intro s
  have hw := Int.mul_nonneg (hw1 t) (hw2 s)
  let S := sumFin 24 (fun a => sumFin 24 (fun b => v1 t a * v2 s b * X a b))
  have hsq : 0 ≤ S * S := sq_nonneg_int S
  have hmul : w1 t * w2 s * S * S = (w1 t * w2 s) * (S * S) := Int.mul_assoc _ _ _
  rw [hmul]
  exact Int.mul_nonneg hw hsq

theorem lovasz_kron_ineq (X : Fin 24 → Fin 24 → Int) :
    10000 * (sumFin 24 (fun a => sumFin 24 (fun b => X a b))) *
            (sumFin 24 (fun c => sumFin 24 (fun d => X c d))) ≤
    sumFin 24 (fun a => sumFin 24 (fun b => sumFin 24 (fun c => sumFin 24 (fun d =>
      M_int a c * M_int b d * X a b * X c d)))) := by
  have hJP := kron_sos_nonneg 1 600 (fun _ => 8000000) (fun _ _ => 1) pWt pVec
    (fun _ => by decide) pWt_nonneg X
  have hPJ := kron_sos_nonneg 600 1 pWt pVec (fun _ => 8000000) (fun _ _ => 1)
    pWt_nonneg (fun _ => by decide) X
  have hPP := kron_sos_nonneg 600 600 pWt pVec pWt pVec pWt_nonneg pWt_nonneg X
  have hsum : 0 ≤
      sumFin 24 (fun a => sumFin 24 (fun b => sumFin 24 (fun c => sumFin 24 (fun d =>
        6400000000 * (M_int a c * M_int b d - 10000) * X a b * X c d)))) := by
    have hcomb :
        sumFin 24 (fun a => sumFin 24 (fun b => sumFin 24 (fun c => sumFin 24 (fun d =>
          6400000000 * (M_int a c * M_int b d - 10000) * X a b * X c d)))) =
        (sumFin 24 (fun a => sumFin 24 (fun b => sumFin 24 (fun c => sumFin 24 (fun d =>
          (sumFin 1 (fun _ => 8000000 * 1 * 1)) * (sumFin 600 (fun s => pWt s * pVec s b * pVec s d)) * X a b * X c d))))) +
        (sumFin 24 (fun a => sumFin 24 (fun b => sumFin 24 (fun c => sumFin 24 (fun d =>
          (sumFin 600 (fun t => pWt t * pVec t a * pVec t c)) * (sumFin 1 (fun _ => 8000000 * 1 * 1)) * X a b * X c d))))) +
        (sumFin 24 (fun a => sumFin 24 (fun b => sumFin 24 (fun c => sumFin 24 (fun d =>
          (sumFin 600 (fun t => pWt t * pVec t a * pVec t c)) * (sumFin 600 (fun s => pWt s * pVec s b * pVec s d)) * X a b * X c d))))) := by
      simp only [← sumFin_add]
      apply sumFin_congr; intro a; apply sumFin_congr; intro b
      apply sumFin_congr; intro c; apply sumFin_congr; intro d
      rw [p_sos_exact a c, p_sos_exact b d]
      have hs1 : sumFin 1 (fun _ : Fin 1 => (8000000 : Int) * 1 * 1) = 8000000 := by decide
      rw [hs1]
      unfold P_int
      have halg : ∀ x y : Int,
          6400000000 * (x * y - 10000) =
          8000000 * (80000 * (y - 100)) +
          80000 * (x - 100) * 8000000 +
          80000 * (x - 100) * (80000 * (y - 100)) := by
        intro x y
        simp only [Int.mul_sub, Int.sub_mul]
        have hxy : 80000 * x * (80000 * y) = 6400000000 * (x * y) := by
          have hc : (80000 : Int) * 80000 = 6400000000 := rfl
          calc 80000 * x * (80000 * y)
              = (80000 * 80000) * (x * y) := by simp only [Int.mul_assoc, Int.mul_left_comm]
            _ = 6400000000 * (x * y) := by rw [hc]
        have hx1 : 80000 * x * (80000 * 100) = 80000 * x * 8000000 := by
          have hc : (80000 : Int) * 100 = 8000000 := rfl
          rw [hc]
        have hy1 : 80000 * 100 * (80000 * y) = 8000000 * (80000 * y) := by
          have hc : (80000 : Int) * 100 = 8000000 := rfl
          rw [hc]
        rw [hxy, hx1, hy1]
        omega
      rw [halg (M_int a c) (M_int b d), Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul]
    rw [hcomb]
    omega
  have hexpJ :
      10000 * (sumFin 24 (fun a => sumFin 24 (fun b => X a b))) *
              (sumFin 24 (fun c => sumFin 24 (fun d => X c d))) =
      sumFin 24 (fun a => sumFin 24 (fun b => sumFin 24 (fun c => sumFin 24 (fun d =>
        10000 * X a b * X c d)))) := by
    rw [← sumFin_mul_left (c := 10000), ← sumFin_mul_right]
    apply sumFin_congr; intro a
    rw [← sumFin_mul_left (c := 10000), ← sumFin_mul_right]
    apply sumFin_congr; intro b
    rw [← sumFin_mul_left]
    apply sumFin_congr; intro c
    rw [← sumFin_mul_left]
  have hdiff :
      sumFin 24 (fun a => sumFin 24 (fun b => sumFin 24 (fun c => sumFin 24 (fun d =>
        6400000000 * (M_int a c * M_int b d - 10000) * X a b * X c d)))) =
      6400000000 * (
        sumFin 24 (fun a => sumFin 24 (fun b => sumFin 24 (fun c => sumFin 24 (fun d =>
          M_int a c * M_int b d * X a b * X c d)))) -
        sumFin 24 (fun a => sumFin 24 (fun b => sumFin 24 (fun c => sumFin 24 (fun d =>
          10000 * X a b * X c d))))) := by
    simp only [← sumFin_sub, ← sumFin_mul_left]
    apply sumFin_congr; intro a; apply sumFin_congr; intro b
    apply sumFin_congr; intro c; apply sumFin_congr; intro d
    rw [Int.mul_sub, Int.sub_mul, Int.sub_mul, Int.mul_sub]
    simp only [Int.mul_assoc]
  rw [hexpJ]
  rw [hdiff] at hsum
  omega

/-! ### 5. EXACT OPTIMALITY THEOREM: Every Independent Set in Q_24^2 Has Size <= 10! -/

structure Q24SqIndep (M : Nat) where
  pt : Fin M → Fin 24 × Fin 24
  pairwise_nonadj : ∀ t s : Fin M, t ≠ s →
    pairNonAdj (q24Pts (pt t).1) (q24Pts (pt s).1) = true ∨
    pairNonAdj (q24Pts (pt t).2) (q24Pts (pt s).2) = true

theorem q24_pairNonAdj_irrefl (a : Fin 24) : pairNonAdj (q24Pts a) (q24Pts a) = false := by
  revert a; decide

theorem Q24SqIndep.entry_zero {M : Nat} (S : Q24SqIndep M) (t s : Fin M) (hne : t ≠ s) :
    M_int (S.pt t).1 (S.pt s).1 * M_int (S.pt t).2 (S.pt s).2 = 0 := by
  cases S.pairwise_nonadj t s hne with
  | inl h1 =>
    have hne1 : (S.pt t).1 ≠ (S.pt s).1 := by
      intro heq; rw [heq, q24_pairNonAdj_irrefl] at h1; cases h1
    rw [hM_nonadj _ _ hne1 h1, Int.zero_mul]
  | inr h2 =>
    have hne2 : (S.pt t).2 ≠ (S.pt s).2 := by
      intro heq; rw [heq, q24_pairNonAdj_irrefl] at h2; cases h2
    rw [hM_nonadj _ _ hne2 h2, Int.mul_zero]

def indVec {M : Nat} (S : Q24SqIndep M) (a b : Fin 24) : Int :=
  sumFin M (fun t => if (S.pt t).1 = a ∧ (S.pt t).2 = b then 1 else 0)

theorem indVec_sum {M : Nat} (S : Q24SqIndep M) :
    sumFin 24 (fun a => sumFin 24 (fun b => indVec S a b)) = (M : Int) := by
  unfold indVec
  conv => lhs; arg 2; intro a; rw [sumFin_comm]
  rw [sumFin_comm]
  have h1 : ∀ t : Fin M,
      sumFin 24 (fun a => sumFin 24 (fun b => if (S.pt t).1 = a ∧ (S.pt t).2 = b then (1 : Int) else 0)) = 1 := by
    intro t
    have hinner : ∀ a : Fin 24,
        sumFin 24 (fun b => if (S.pt t).1 = a ∧ (S.pt t).2 = b then (1 : Int) else 0) =
        if a = (S.pt t).1 then 1 else 0 := by
      intro a
      cases Decidable.em (a = (S.pt t).1) with
      | inl ha =>
        subst ha
        simp only [↓reduceIte, true_and]
        have heq : sumFin 24 (fun b => if (S.pt t).2 = b then (1 : Int) else 0) =
            sumFin 24 (fun b => if b = (S.pt t).2 then (1 : Int) else 0) := by
          apply sumFin_congr; intro b
          cases Decidable.em (b = (S.pt t).2) with
          | inl hb => subst hb; simp
          | inr hb =>
            have hb' : (S.pt t).2 ≠ b := fun h => hb h.symm
            simp [hb, hb']
        rw [heq, sumFin_single]
      | inr ha =>
        have ha' : (S.pt t).1 ≠ a := fun h => ha h.symm
        simp only [ha, ha', false_and, ↓reduceIte]
        exact sumFin_zero 24
    rw [sumFin_congr 24 _ _ hinner, sumFin_single]
  rw [sumFin_congr M _ (fun _ => 1) h1, sumFin_const, Int.mul_one]

theorem indVec_quad {M : Nat} (S : Q24SqIndep M) :
    sumFin 24 (fun a => sumFin 24 (fun b => sumFin 24 (fun c => sumFin 24 (fun d =>
      M_int a c * M_int b d * indVec S a b * indVec S c d)))) =
    108900 * (M : Int) := by
  have hcollapse : ∀ (F : Fin 24 → Fin 24 → Int),
      sumFin 24 (fun a => sumFin 24 (fun b => F a b * indVec S a b)) =
      sumFin M (fun t => F (S.pt t).1 (S.pt t).2) := by
    intro F
    unfold indVec
    have h1 : ∀ a b, F a b * sumFin M (fun t => if (S.pt t).1 = a ∧ (S.pt t).2 = b then (1 : Int) else 0) =
        sumFin M (fun t => if (S.pt t).1 = a ∧ (S.pt t).2 = b then F a b else 0) := by
      intro a b
      rw [← sumFin_mul_left]
      apply sumFin_congr; intro t
      split <;> simp
    simp only [h1]
    conv => lhs; arg 2; intro a; rw [sumFin_comm]
    rw [sumFin_comm]
    apply sumFin_congr; intro t
    have hinner : ∀ a : Fin 24,
        sumFin 24 (fun b => if (S.pt t).1 = a ∧ (S.pt t).2 = b then F a b else 0) =
        if a = (S.pt t).1 then F (S.pt t).1 (S.pt t).2 else 0 := by
      intro a
      cases Decidable.em (a = (S.pt t).1) with
      | inl ha =>
        subst ha
        simp only [↓reduceIte, true_and]
        have heq : sumFin 24 (fun b => if (S.pt t).2 = b then F (S.pt t).1 b else 0) =
            sumFin 24 (fun b => if b = (S.pt t).2 then F (S.pt t).1 (S.pt t).2 else 0) := by
          apply sumFin_congr; intro b
          cases Decidable.em (b = (S.pt t).2) with
          | inl hb => subst hb; simp
          | inr hb =>
            have hb' : (S.pt t).2 ≠ b := fun h => hb h.symm
            simp [hb, hb']
        rw [heq, sumFin_single]
      | inr ha =>
        have ha' : (S.pt t).1 ≠ a := fun h => ha h.symm
        simp only [ha, ha', false_and, ↓reduceIte]
        exact sumFin_zero 24
    rw [sumFin_congr 24 _ _ hinner, sumFin_single]
  have hcd : ∀ a b,
      sumFin 24 (fun c => sumFin 24 (fun d => M_int a c * M_int b d * indVec S a b * indVec S c d)) =
      (sumFin M (fun s => M_int a (S.pt s).1 * M_int b (S.pt s).2)) * indVec S a b := by
    intro a b
    have hre : sumFin 24 (fun c => sumFin 24 (fun d => M_int a c * M_int b d * indVec S a b * indVec S c d)) =
        sumFin 24 (fun c => sumFin 24 (fun d => (M_int a c * M_int b d * indVec S c d) * indVec S a b)) := by
      apply sumFin_congr; intro c; apply sumFin_congr; intro d
      simp only [Int.mul_left_comm, Int.mul_comm]
    rw [hre]
    simp only [sumFin_mul_right]
    rw [hcollapse (fun c d => M_int a c * M_int b d)]
  simp only [hcd]
  rw [hcollapse (fun a b => sumFin M (fun s => M_int a (S.pt s).1 * M_int b (S.pt s).2))]
  have hdiag : ∀ t : Fin M,
      sumFin M (fun s => M_int (S.pt t).1 (S.pt s).1 * M_int (S.pt t).2 (S.pt s).2) = 108900 := by
    intro t
    have hpt : ∀ s : Fin M,
        M_int (S.pt t).1 (S.pt s).1 * M_int (S.pt t).2 (S.pt s).2 =
        if s = t then 108900 else 0 := by
      intro s
      cases Decidable.em (s = t) with
      | inl hst =>
        subst hst
        simp [hM_diag]
      | inr hne =>
        have hts : t ≠ s := fun h => hne h.symm
        simp [hne, S.entry_zero t s hts]
    rw [sumFin_congr M _ _ hpt, sumFin_single]
  rw [sumFin_congr M _ (fun _ => 108900) hdiag, sumFin_const, Int.mul_comm]

/-- EXACT DUAL OPTIMALITY THEOREM (100% Pure Constructive, ZERO Classical.choice, ZERO sorry!):
    Every independent set S in Q_24^{boxtimes 2} has size M <= 10!
    Together with W_10 (|W_10| = 10) in CertBarC7WorldRecord.lean, alpha(Q_24^2) = 10 EXACTLY! -/
theorem q24_sq_alpha_le_10 {M : Nat} (S : Q24SqIndep M) : M ≤ 10 := by
  have hineq := lovasz_kron_ineq (indVec S)
  rw [indVec_sum S, indVec_quad S] at hineq
  cases Nat.decLe M 10 with
  | isTrue h => exact h
  | isFalse hgt =>
    have h11 : 11 ≤ M := by omega
    have h11i : (11 : Int) ≤ (M : Int) := Int.ofNat_le.mpr h11
    have hmul : (110000 : Int) * (M : Int) ≤ 10000 * (M : Int) * (M : Int) := by
      have h1 : (110000 : Int) ≤ 10000 * (M : Int) := by omega
      exact Int.mul_le_mul_of_nonneg_right h1 (by omega)
    omega

end CertQ24OptimalityDual

#print axioms CertQ24OptimalityDual.hM_symm
#print axioms CertQ24OptimalityDual.hM_diag
#print axioms CertQ24OptimalityDual.hM_nonadj
#print axioms CertQ24OptimalityDual.hE_dd
#print axioms CertQ24OptimalityDual.e_sos_exact
#print axioms CertQ24OptimalityDual.p_sos_exact
#print axioms CertQ24OptimalityDual.lovasz_kron_ineq
#print axioms CertQ24OptimalityDual.q24_sq_alpha_le_10
