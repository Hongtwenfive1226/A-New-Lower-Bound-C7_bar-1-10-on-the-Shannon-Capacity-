/-
  CertBarC7WorldRecord.lean
  100% Pure Constructive Lean 4.36.0 Formalization (ZERO Mathlib, ZERO Classical.choice,
  ZERO sorry, ZERO native_decide / Lean.ofReduceBool!) of the New Classical Shannon Capacity
  Lower Bound for the Complement of the 7-Cycle:

      Theta(bar(C_7)) >= sqrt(1 + sqrt(10)) = 2.0401660864175684...

  Strictly improves:
    - Bohman-Holzman (2003):        17^(1/4) = 2.03054318...
    - Zhu (2024) / Tomar (2026):    35^(1/5) = 2.03616800...

  Main formally verified theorems:
    1. `w3_valid` & `w10_valid`:
         Exact kernel verification of the 3-point IS in Q_24 and 10-point IS in Q_24^2.
    2. `liftCode (N : Nat) : IndepCode (2 * N) (binomCap N)`:
         Explicit constructive independent set in bar(C_7)^{boxtimes 2N} for EVERY N : Nat,
         with exact size `binomCap N = zsqrt10A N + 3 * zsqrt10B N`.
    3. `bar_c7_d8_293` & `bar_c7_d8_beats_bh`:
         Explicit 293-code in bar(C_7)^8 (293 > 17^2 = 289).
    4. `bar_c7_d16_87785` & `bar_c7_d16_beats_tomar_35_fifth`:
         Explicit 87,785-code in bar(C_7)^16 with 87785^5 > 35^16 (i.e. 87785^(1/16) > 35^(1/5)).
    5. `asymptotic_capacity_lower_bound`:
         For EVERY rational p/q <= sqrt(1 + sqrt(10)) and EVERY N : Nat,
           9 * p^(2*N) <= 10 * q^(2*N) * binomCap N
         (instantiated concretely at p/q = 20401660864 / 10000000000 in `concrete_decimal_bound`).
-/

namespace CertBarC7WorldRecord

/-! ### 1. Exact Graph Definition of bar(C_7) and its Strong Powers -/

/-- Two vertices a, b in Z_7 are non-adjacent in bar(C_7) iff (a - b) mod 7 in {1, 6}. -/
def barC7NonAdj1 (a b : Fin 7) : Bool :=
  let d := (a.val + 7 - b.val) % 7
  d == 1 || d == 6

/-- Two words of equal length are non-adjacent in bar(C_7)^{boxtimes d} iff they are
    non-adjacent in at least one coordinate. -/
def wordNonAdj : List (Fin 7) → List (Fin 7) → Prop
  | [], _ => False
  | _, [] => False
  | a :: xs, b :: ys => barC7NonAdj1 a b = true ∨ wordNonAdj xs ys

/-- Functional-coordinate version of non-adjacency in bar(C_7)^{boxtimes d}. -/
def barC7NonAdj {d : Nat} (u v : Fin d → Fin 7) : Prop :=
  ∃ k : Fin d, barC7NonAdj1 (u k) (v k) = true

/-- An independent set (zero-error code) of size M in bar(C_7)^{boxtimes d}. -/
structure IndepCode (d M : Nat) where
  word : Fin M → (Fin d → Fin 7)
  pairwise_nonadj : ∀ i j : Fin M, i ≠ j → barC7NonAdj (word i) (word j)

theorem barC7NonAdj1_symm (a b : Fin 7) : barC7NonAdj1 a b = barC7NonAdj1 b a := by
  revert a b; decide

theorem barC7NonAdj1_irrefl (a : Fin 7) : barC7NonAdj1 a a = false := by
  revert a; decide

theorem IndepCode.injective {d M : Nat} (C : IndepCode d M) :
    ∀ i j : Fin M, C.word i = C.word j → i = j := by
  intro i j h
  cases Decidable.em (i = j) with
  | inl hij => exact hij
  | inr hne =>
    obtain ⟨k, hk⟩ := C.pairwise_nonadj i j hne
    rw [h, barC7NonAdj1_irrefl] at hk
    cases hk

theorem wordNonAdj_symm : ∀ {xs ys : List (Fin 7)}, wordNonAdj xs ys → wordNonAdj ys xs
  | [], _, h => False.elim h
  | _ :: _, [], h => False.elim h
  | a :: xs, b :: ys, Or.inl h => Or.inl (by rw [barC7NonAdj1_symm]; exact h)
  | _ :: _, _ :: _, Or.inr h => Or.inr (wordNonAdj_symm h)

theorem wordNonAdj_to_fin {d : Nat} {xs ys : List (Fin 7)}
    (hx : xs.length = d) (hy : ys.length = d) (h : wordNonAdj xs ys) :
    barC7NonAdj (fun k : Fin d => xs[k.val]'(by omega)) (fun k : Fin d => ys[k.val]'(by omega)) := by
  induction xs generalizing ys d with
  | nil => cases h
  | cons a xs ih =>
    cases ys with
    | nil => cases h
    | cons b ys =>
      cases d with
      | zero => simp at hx
      | succ d' =>
        cases h with
        | inl h0 =>
          exact ⟨⟨0, Nat.zero_lt_succ d'⟩, h0⟩
        | inr htail =>
          have hx' : xs.length = d' := by simp at hx; omega
          have hy' : ys.length = d' := by simp at hy; omega
          obtain ⟨k, hk⟩ := ih hx' hy' htail
          exact ⟨⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩, hk⟩

/-! ### 2. Residual Subgraph Q_24 = bar(C_7)^2 \ N[(0, 0)] and Exact Witnesses W_3, W_10 -/

abbrev Pair := Fin 7 × Fin 7

/-- Membership in Q_24: non-adjacent to (0, 0) in bar(C_7)^2. -/
def inQ24 (p : Pair) : Bool :=
  barC7NonAdj1 p.1 0 || barC7NonAdj1 p.2 0

def pairNonAdj (p q : Pair) : Bool :=
  barC7NonAdj1 p.1 q.1 || barC7NonAdj1 p.2 q.2

def quadNonAdj (u v : Pair × Pair) : Bool :=
  pairNonAdj u.1 v.1 || pairNonAdj u.2 v.2

/-- Explicit 3-point independent set W_3 in Q_24. -/
def w3 : Fin 3 → Pair
  | ⟨0, _⟩ => (0, 1)
  | ⟨1, _⟩ => (1, 0)
  | ⟨2, _⟩ => (6, 6)

/-- Explicit 10-point independent set W_10 in Q_24^2 (discovered by Probe E39). -/
def w10 : Fin 10 → Pair × Pair
  | ⟨0, _⟩ => ((0, 1), (0, 1))
  | ⟨1, _⟩ => ((1, 2), (4, 6))
  | ⟨2, _⟩ => ((1, 4), (5, 6))
  | ⟨3, _⟩ => ((2, 6), (1, 4))
  | ⟨4, _⟩ => ((3, 1), (6, 2))
  | ⟨5, _⟩ => ((4, 6), (1, 5))
  | ⟨6, _⟩ => ((5, 1), (6, 3))
  | ⟨7, _⟩ => ((6, 0), (6, 0))
  | ⟨8, _⟩ => ((6, 3), (2, 1))
  | ⟨9, _⟩ => ((6, 5), (3, 1))

theorem w3_in_q24 : ∀ i : Fin 3, inQ24 (w3 i) = true := by decide

theorem w3_pairwise_nonadj : ∀ i j : Fin 3, i ≠ j → pairNonAdj (w3 i) (w3 j) = true := by decide

theorem w10_in_q24_fst : ∀ i : Fin 10, inQ24 (w10 i).1 = true := by decide

theorem w10_in_q24_snd : ∀ i : Fin 10, inQ24 (w10 i).2 = true := by decide

theorem w10_pairwise_nonadj : ∀ i j : Fin 10, i ≠ j → quadNonAdj (w10 i) (w10 j) = true := by decide

theorem pairNonAdj_head (p q : Pair) (xs ys : List (Fin 7))
    (h : pairNonAdj p q = true) : wordNonAdj (p.1 :: p.2 :: xs) (q.1 :: q.2 :: ys) := by
  simp only [pairNonAdj, Bool.or_eq_true] at h
  cases h with
  | inl h1 => exact Or.inl h1
  | inr h2 => exact Or.inr (Or.inl h2)

theorem inQ24_nonadj_zero (p : Pair) (h : inQ24 p = true) : pairNonAdj p (0, 0) = true := h

theorem inQ24_zero_nonadj (p : Pair) (h : inQ24 p = true) : pairNonAdj (0, 0) p = true := by
  simp only [inQ24, pairNonAdj, Bool.or_eq_true] at h ⊢
  cases h with
  | inl h1 => exact Or.inl (by rw [barC7NonAdj1_symm]; exact h1)
  | inr h2 => exact Or.inr (by rw [barC7NonAdj1_symm]; exact h2)

/-! ### 3. General Constructive Binomial Lifting for EVERY N : Nat -/

def countTrue : List Bool → Nat
  | [] => 0
  | false :: rest => countTrue rest
  | true :: rest => countTrue rest + 1

def maskWeight (m : List Bool) : Nat :=
  10 ^ (countTrue m / 2) * 3 ^ (countTrue m % 2)

def fin3List : List (Fin 3) := [0, 1, 2]
def fin10List : List (Fin 10) := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]

theorem fin3List_nodup : fin3List.Nodup := by decide
theorem fin10List_nodup : fin10List.Nodup := by decide

/-- Generate all lifted 2N-words supported on a boolean mask `m`:
    - `pending = none`: ready to start a new W_10 pair (if another `true` follows) or place W_3 (if last `true`).
    - `pending = some p2`: carrying the second 2D block `p2` of an active W_10 pair to the next `true` slot. -/
def genMask : Option Pair → List Bool → List (List (Fin 7))
  | none, [] => [[]]
  | some _, [] => [[]]
  | none, false :: rest =>
      (genMask none rest).map (fun w => (0 : Fin 7) :: (0 : Fin 7) :: w)
  | some p2, false :: rest =>
      (genMask (some p2) rest).map (fun w => (0 : Fin 7) :: (0 : Fin 7) :: w)
  | some p2, true :: rest =>
      (genMask none rest).map (fun w => p2.1 :: p2.2 :: w)
  | none, true :: rest =>
      match countTrue rest with
      | 0 =>
        fin3List.flatMap (fun i =>
          (genMask none rest).map (fun w => (w3 i).1 :: (w3 i).2 :: w))
      | _ + 1 =>
        fin10List.flatMap (fun i =>
          (genMask (some (w10 i).2) rest).map (fun w => (w10 i).1.1 :: (w10 i).1.2 :: w))

def allMasks : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 =>
      (allMasks n).map (fun m => false :: m) ++ (allMasks n).map (fun m => true :: m)

def liftWords (N : Nat) : List (List (Fin 7)) :=
  (allMasks N).flatMap (genMask none)

/-- Word length invariant: every word generated for mask `m` has exact length `2 * m.length`. -/
theorem genMask_word_len :
    ∀ (m : List Bool) (pend : Option Pair) (w : List (Fin 7)),
      w ∈ genMask pend m → w.length = 2 * m.length
  | [], none, w, hw => by
      simp [genMask] at hw; subst hw; rfl
  | [], some _, w, hw => by
      simp [genMask] at hw; subst hw; rfl
  | false :: rest, none, w, hw => by
      simp only [genMask, List.mem_map] at hw
      obtain ⟨w', hw', rfl⟩ := hw
      have ih := genMask_word_len rest none w' hw'
      simp [ih]; omega
  | false :: rest, some p2, w, hw => by
      simp only [genMask, List.mem_map] at hw
      obtain ⟨w', hw', rfl⟩ := hw
      have ih := genMask_word_len rest (some p2) w' hw'
      simp [ih]; omega
  | true :: rest, some p2, w, hw => by
      simp only [genMask, List.mem_map] at hw
      obtain ⟨w', hw', rfl⟩ := hw
      have ih := genMask_word_len rest none w' hw'
      simp [ih]; omega
  | true :: rest, none, w, hw => by
      simp only [genMask] at hw
      cases hc : countTrue rest with
      | zero =>
        simp only [hc, List.mem_flatMap, List.mem_map] at hw
        obtain ⟨_, _, w', hw', rfl⟩ := hw
        have ih := genMask_word_len rest none w' hw'
        simp [ih]; omega
      | succ k =>
        simp only [hc, List.mem_flatMap, List.mem_map] at hw
        obtain ⟨_, _, w', hw', rfl⟩ := hw
        have ih := genMask_word_len rest (some _) w' hw'
        simp [ih]; omega

/-- Support signature invariant: a word generated for mask `m` has (0,0) on every `false` block
    and an element of Q_24 on every `true` block. -/
def matchesMask : List Bool → List (Fin 7) → Prop
  | [], [] => True
  | false :: rest, a :: b :: w => a = 0 ∧ b = 0 ∧ matchesMask rest w
  | true :: rest, a :: b :: w => inQ24 (a, b) = true ∧ matchesMask rest w
  | _, _ => False

theorem genMask_matchesMask :
    ∀ (m : List Bool) (pend : Option Pair)
      (_ : ∀ p, pend = some p → inQ24 p = true)
      (w : List (Fin 7)),
      w ∈ genMask pend m → matchesMask m w
  | [], none, _, w, hw => by
      simp [genMask] at hw; subst hw; trivial
  | [], some _, _, w, hw => by
      simp [genMask] at hw; subst hw; trivial
  | false :: rest, none, _, w, hw => by
      simp only [genMask, List.mem_map] at hw
      obtain ⟨w', hw', rfl⟩ := hw
      exact ⟨rfl, rfl, genMask_matchesMask rest none (fun _ h => by cases h) w' hw'⟩
  | false :: rest, some p2, hp, w, hw => by
      simp only [genMask, List.mem_map] at hw
      obtain ⟨w', hw', rfl⟩ := hw
      exact ⟨rfl, rfl, genMask_matchesMask rest (some p2) hp w' hw'⟩
  | true :: rest, some p2, hp, w, hw => by
      simp only [genMask, List.mem_map] at hw
      obtain ⟨w', hw', rfl⟩ := hw
      exact ⟨hp p2 rfl, genMask_matchesMask rest none (fun _ h => by cases h) w' hw'⟩
  | true :: rest, none, _, w, hw => by
      simp only [genMask] at hw
      cases hc : countTrue rest with
      | zero =>
        simp only [hc, List.mem_flatMap, List.mem_map] at hw
        obtain ⟨i, _, w', hw', rfl⟩ := hw
        exact ⟨w3_in_q24 i, genMask_matchesMask rest none (fun _ h => by cases h) w' hw'⟩
      | succ k =>
        simp only [hc, List.mem_flatMap, List.mem_map] at hw
        obtain ⟨i, _, w', hw', rfl⟩ := hw
        exact ⟨w10_in_q24_fst i,
          genMask_matchesMask rest (some (w10 i).2)
            (fun p h => by cases h; exact w10_in_q24_snd i) w' hw'⟩

/-- Any two words matching DISTINCT masks of the same length are automatically non-adjacent! -/
theorem diff_masks_nonadj :
    ∀ {m1 m2 : List Bool} {w1 w2 : List (Fin 7)},
      m1.length = m2.length → m1 ≠ m2 →
      matchesMask m1 w1 → matchesMask m2 w2 → wordNonAdj w1 w2
  | [], [], _, _, _, hne, _, _ => absurd rfl hne
  | b1 :: r1, b2 :: r2, w1, w2, hlen, hne, hm1, hm2 => by
      cases b1 <;> cases b2
      · cases w1 with
        | nil => cases hm1
        | cons a1 t1 => cases t1 with
          | nil => cases hm1
          | cons b1' w1' => cases w2 with
            | nil => cases hm2
            | cons a2 t2 => cases t2 with
              | nil => cases hm2
              | cons b2' w2' =>
                have hrne : r1 ≠ r2 := fun h => hne (by rw [h])
                exact Or.inr (Or.inr (diff_masks_nonadj (by simp at hlen; exact hlen) hrne hm1.2.2 hm2.2.2))
      · cases w1 with
        | nil => cases hm1
        | cons a1 t1 => cases t1 with
          | nil => cases hm1
          | cons b1' w1' => cases w2 with
            | nil => cases hm2
            | cons a2 t2 => cases t2 with
              | nil => cases hm2
              | cons b2' w2' =>
                rcases hm1 with ⟨rfl, rfl, _⟩
                exact pairNonAdj_head (0, 0) (a2, b2') w1' w2' (inQ24_zero_nonadj (a2, b2') hm2.1)
      · cases w1 with
        | nil => cases hm1
        | cons a1 t1 => cases t1 with
          | nil => cases hm1
          | cons b1' w1' => cases w2 with
            | nil => cases hm2
            | cons a2 t2 => cases t2 with
              | nil => cases hm2
              | cons b2' w2' =>
                rcases hm2 with ⟨rfl, rfl, _⟩
                exact pairNonAdj_head (a1, b1') (0, 0) w1' w2' (inQ24_nonadj_zero (a1, b1') hm1.1)
      · cases w1 with
        | nil => cases hm1
        | cons a1 t1 => cases t1 with
          | nil => cases hm1
          | cons b1' w1' => cases w2 with
            | nil => cases hm2
            | cons a2 t2 => cases t2 with
              | nil => cases hm2
              | cons b2' w2' =>
                have hrne : r1 ≠ r2 := fun h => hne (by rw [h])
                exact Or.inr (Or.inr (diff_masks_nonadj (by simp at hlen; exact hlen) hrne hm1.2 hm2.2))

/-- Key pending-pair lemma: if `countTrue m >= 1` and `pairNonAdj p1 p2 = true`, then EVERY
    word in `genMask (some p1) m` is non-adjacent to EVERY word in `genMask (some p2) m`! -/
theorem genMask_pending_nonadj :
    ∀ (m : List Bool) (p1 p2 : Pair) (w1 w2 : List (Fin 7)),
      0 < countTrue m →
      pairNonAdj p1 p2 = true →
      w1 ∈ genMask (some p1) m →
      w2 ∈ genMask (some p2) m →
      wordNonAdj w1 w2
  | [], _, _, _, _, hpos, _, _, _ => by simp [countTrue] at hpos
  | false :: rest, p1, p2, w1, w2, hpos, hp, hw1, hw2 => by
      simp only [genMask, List.mem_map] at hw1 hw2
      obtain ⟨u1, hu1, rfl⟩ := hw1
      obtain ⟨u2, hu2, rfl⟩ := hw2
      simp only [countTrue] at hpos
      exact Or.inr (Or.inr (genMask_pending_nonadj rest p1 p2 u1 u2 hpos hp hu1 hu2))
  | true :: rest, p1, p2, w1, w2, _, hp, hw1, hw2 => by
      simp only [genMask, List.mem_map] at hw1 hw2
      obtain ⟨u1, _, rfl⟩ := hw1
      obtain ⟨u2, _, rfl⟩ := hw2
      exact pairNonAdj_head p1 p2 u1 u2 hp

/-- Helper for `List.Pairwise` under `List.map`. -/
theorem pairwise_map_prepend {R : List (Fin 7) → List (Fin 7) → Prop} (a b : Fin 7)
    (hstep : ∀ u v, R u v → R (a :: b :: u) (a :: b :: v)) :
    ∀ {L : List (List (Fin 7))}, L.Pairwise R → (L.map (fun w => a :: b :: w)).Pairwise R
  | [], _ => List.Pairwise.nil
  | x :: xs, List.Pairwise.cons hx hxs => by
      simp only [List.map_cons, List.pairwise_cons]
      refine ⟨?_, pairwise_map_prepend a b hstep hxs⟩
      intro y hy
      simp only [List.mem_map] at hy
      obtain ⟨z, hz, rfl⟩ := hy
      exact hstep x z (hx z hz)

/-- Helper for `List.Pairwise` under `List.flatMap`. -/
theorem pairwise_flatMap {α β : Type} {R : β → β → Prop} {f : α → List β} :
    ∀ {xs : List α},
      (∀ a ∈ xs, (f a).Pairwise R) →
      xs.Pairwise (fun a b => ∀ u ∈ f a, ∀ v ∈ f b, R u v) →
      (xs.flatMap f).Pairwise R
  | [], _, _ => List.Pairwise.nil
  | a :: xs, hall, List.Pairwise.cons hcross hrest => by
      simp only [List.flatMap_cons]
      refine List.pairwise_append.mpr ⟨hall a (List.mem_cons_self ..), ?_, ?_⟩
      · exact pairwise_flatMap (fun b hb => hall b (List.mem_cons_of_mem a hb)) hrest
      · intro u hu v hv
        simp only [List.mem_flatMap] at hv
        obtain ⟨b, hb, hvb⟩ := hv
        exact hcross b hb u hu v hvb

/-- Every mask's generated list `genMask pend m` is strictly pairwise non-adjacent! -/
theorem genMask_pairwise_nonadj :
    ∀ (m : List Bool) (pend : Option Pair), (genMask pend m).Pairwise wordNonAdj
  | [], none => List.Pairwise.cons (fun _ h => by cases h) List.Pairwise.nil
  | [], some _ => List.Pairwise.cons (fun _ h => by cases h) List.Pairwise.nil
  | false :: rest, none =>
      pairwise_map_prepend 0 0 (fun _ _ h => Or.inr (Or.inr h)) (genMask_pairwise_nonadj rest none)
  | false :: rest, some p2 =>
      pairwise_map_prepend 0 0 (fun _ _ h => Or.inr (Or.inr h)) (genMask_pairwise_nonadj rest (some p2))
  | true :: rest, some p2 =>
      pairwise_map_prepend p2.1 p2.2 (fun _ _ h => Or.inr (Or.inr h)) (genMask_pairwise_nonadj rest none)
  | true :: rest, none => by
      simp only [genMask]
      cases hc : countTrue rest with
      | zero =>
        refine pairwise_flatMap ?_ ?_
        · intro i _
          exact pairwise_map_prepend (w3 i).1 (w3 i).2
            (fun _ _ h => Or.inr (Or.inr h)) (genMask_pairwise_nonadj rest none)
        · exact List.Pairwise.imp (fun {i j} hij u hu v hv => by
            simp only [List.mem_map] at hu hv
            obtain ⟨u', _, rfl⟩ := hu
            obtain ⟨v', _, rfl⟩ := hv
            exact pairNonAdj_head (w3 i) (w3 j) u' v' (w3_pairwise_nonadj i j hij))
            fin3List_nodup
      | succ k =>
        have hpos : 0 < countTrue rest := by rw [hc]; exact Nat.zero_lt_succ k
        refine pairwise_flatMap ?_ ?_
        · intro i _
          exact pairwise_map_prepend (w10 i).1.1 (w10 i).1.2
            (fun _ _ h => Or.inr (Or.inr h)) (genMask_pairwise_nonadj rest (some (w10 i).2))
        · exact List.Pairwise.imp (fun {i j} hij u hu v hv => by
            simp only [List.mem_map] at hu hv
            obtain ⟨u', hu', rfl⟩ := hu
            obtain ⟨v', hv', rfl⟩ := hv
            have hq := w10_pairwise_nonadj i j hij
            simp only [quadNonAdj, Bool.or_eq_true] at hq
            cases hq with
            | inl h1 => exact pairNonAdj_head (w10 i).1 (w10 j).1 u' v' h1
            | inr h2 => exact Or.inr (Or.inr (genMask_pending_nonadj rest (w10 i).2 (w10 j).2 u' v' hpos h2 hu' hv')))
            fin10List_nodup

/-- All masks in `allMasks N` have exact length `N` and are pairwise distinct. -/
theorem allMasks_len : ∀ (N : Nat) (m : List Bool), m ∈ allMasks N → m.length = N
  | 0, m, hm => by simp [allMasks] at hm; subst hm; rfl
  | n + 1, m, hm => by
      simp only [allMasks, List.mem_append, List.mem_map] at hm
      rcases hm with ⟨m', hm', rfl⟩ | ⟨m', hm', rfl⟩ <;> simp [allMasks_len n m' hm']

theorem nodup_map_cons (b : Bool) : ∀ {L : List (List Bool)}, L.Nodup → (L.map (fun m => b :: m)).Nodup
  | [], _ => List.Pairwise.nil
  | x :: xs, List.Pairwise.cons hx hxs => by
      simp only [List.map_cons, List.nodup_cons]
      refine ⟨?_, nodup_map_cons b hxs⟩
      intro hmem
      simp only [List.mem_map] at hmem
      obtain ⟨y, hy, heq⟩ := hmem
      have hxy : y = x := (List.cons.inj heq).2
      exact hx y hy hxy.symm

theorem allMasks_nodup : ∀ N : Nat, (allMasks N).Nodup
  | 0 => List.Pairwise.cons (fun _ h => by cases h) List.Pairwise.nil
  | n + 1 => by
      simp only [allMasks]
      refine List.nodup_append.mpr ⟨nodup_map_cons false (allMasks_nodup n), nodup_map_cons true (allMasks_nodup n), ?_⟩
      intro a ha b hb hab
      simp only [List.mem_map] at ha hb
      obtain ⟨_, _, rfl⟩ := ha
      obtain ⟨_, _, rfl⟩ := hb
      cases hab

/-- Master theorem: `liftWords N` is strictly pairwise non-adjacent in bar(C_7)^{boxtimes 2N}! -/
theorem liftWords_pairwise_nonadj (N : Nat) : (liftWords N).Pairwise wordNonAdj := by
  refine pairwise_flatMap (fun m _ => genMask_pairwise_nonadj m none) ?_
  have hnd := allMasks_nodup N
  have hlen : ∀ m ∈ allMasks N, m.length = N := allMasks_len N
  -- Combine Nodup with uniform length
  suffices ∀ {L : List (List Bool)}, L.Nodup → (∀ m ∈ L, m.length = N) →
      L.Pairwise (fun m1 m2 => ∀ u ∈ genMask none m1, ∀ v ∈ genMask none m2, wordNonAdj u v) from
    this hnd hlen
  intro L hndL hlenL
  induction L with
  | nil => exact List.Pairwise.nil
  | cons m1 rest ih =>
    cases hndL with
    | cons h1 hrest =>
      refine List.Pairwise.cons ?_ (ih hrest (fun m hm => hlenL m (List.mem_cons_of_mem m1 hm)))
      intro m2 hm2 u hu v hv
      have hne : m1 ≠ m2 := h1 m2 hm2
      have hl : m1.length = m2.length := by
        rw [hlenL m1 (List.mem_cons_self ..), hlenL m2 (List.mem_cons_of_mem m1 hm2)]
      exact diff_masks_nonadj hl hne
        (genMask_matchesMask m1 none (fun _ h => by cases h) u hu)
        (genMask_matchesMask m2 none (fun _ h => by cases h) v hv)

theorem liftWords_word_len (N : Nat) (w : List (Fin 7)) (hw : w ∈ liftWords N) :
    w.length = 2 * N := by
  simp only [liftWords, List.mem_flatMap] at hw
  obtain ⟨m, hm, hw'⟩ := hw
  rw [genMask_word_len m none w hw', allMasks_len N m hm]

/-! ### 4. Exact Cardinality Formula: `(liftWords N).length = a_N + 3 * b_N` -/

/-- Exact pair (a_N, b_N) of (1 + sqrt(10))^N = a_N + b_N * sqrt(10) in Z[sqrt(10)]. -/
def zsqrt10 : Nat → Nat × Nat
  | 0 => (1, 0)
  | n + 1 =>
      let p := zsqrt10 n
      (p.1 + 10 * p.2, p.1 + p.2)

def zsqrt10A (n : Nat) : Nat := (zsqrt10 n).1
def zsqrt10B (n : Nat) : Nat := (zsqrt10 n).2

theorem zsqrt10A_zero : zsqrt10A 0 = 1 := rfl
theorem zsqrt10B_zero : zsqrt10B 0 = 0 := rfl
theorem zsqrt10A_succ (n : Nat) : zsqrt10A (n + 1) = zsqrt10A n + 10 * zsqrt10B n := rfl
theorem zsqrt10B_succ (n : Nat) : zsqrt10B (n + 1) = zsqrt10A n + zsqrt10B n := rfl

theorem list_sum_map_const {α : Type} (c : Nat) :
    ∀ (L : List α), (L.map (fun _ => c)).sum = L.length * c
  | [] => by simp
  | _ :: xs => by
      simp only [List.map_cons, List.sum_cons, List.length_cons, list_sum_map_const c xs]
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]

/-- Exact cardinality of our constructed code in bar(C_7)^{boxtimes 2N}. -/
def binomCap (N : Nat) : Nat :=
  zsqrt10A N + 3 * zsqrt10B N

theorem flatMap_len_eq {α β : Type} (f : α → List β) :
    ∀ (L : List α), (L.flatMap f).length = (L.map (fun x => (f x).length)).sum
  | [] => rfl
  | x :: xs => by
      simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons, flatMap_len_eq f xs]

theorem genMask_len_both :
    ∀ (m : List Bool),
      (genMask none m).length = maskWeight m ∧
      (∀ p : Pair, 0 < countTrue m →
        (genMask (some p) m).length = 10 ^ ((countTrue m - 1) / 2) * 3 ^ ((countTrue m - 1) % 2))
  | [] => ⟨by simp [genMask, maskWeight, countTrue], fun _ h => by simp [countTrue] at h⟩
  | false :: rest => by
      obtain ⟨ih0, ih1⟩ := genMask_len_both rest
      refine ⟨?_, ?_⟩
      · simp only [genMask, List.length_map, maskWeight, countTrue] at ih0 ⊢
        exact ih0
      · intro p hp
        simp only [genMask, List.length_map, countTrue] at hp ⊢
        exact ih1 p hp
  | true :: rest => by
      obtain ⟨ih0, ih1⟩ := genMask_len_both rest
      refine ⟨?_, ?_⟩
      · simp only [genMask]
        cases hc : countTrue rest with
        | zero =>
          rw [flatMap_len_eq]
          simp only [List.length_map, ih0, maskWeight, countTrue, hc, fin3List]
          decide
        | succ k =>
          have hpos : 0 < countTrue rest := by rw [hc]; exact Nat.zero_lt_succ k
          have hlen_each : ∀ i : Fin 10,
              ((genMask (some (w10 i).2) rest).map (fun w => (w10 i).1.1 :: (w10 i).1.2 :: w)).length =
              10 ^ ((countTrue rest - 1) / 2) * 3 ^ ((countTrue rest - 1) % 2) := by
            intro i
            rw [List.length_map]
            exact ih1 (w10 i).2 hpos
          have hflat : (fin10List.flatMap (fun i =>
              (genMask (some (w10 i).2) rest).map (fun w => (w10 i).1.1 :: (w10 i).1.2 :: w))).length =
              10 * (10 ^ ((countTrue rest - 1) / 2) * 3 ^ ((countTrue rest - 1) % 2)) := by
            rw [flatMap_len_eq]
            have hmap : fin10List.map (fun i =>
                ((genMask (some (w10 i).2) rest).map (fun w => (w10 i).1.1 :: (w10 i).1.2 :: w)).length) =
                fin10List.map (fun _ => 10 ^ ((countTrue rest - 1) / 2) * 3 ^ ((countTrue rest - 1) % 2)) := by
              apply List.map_congr_left
              intro i _
              exact hlen_each i
            rw [hmap, list_sum_map_const]
            rfl
          rw [hflat]
          simp only [maskWeight, countTrue]
          have hdiv : (countTrue rest + 1) / 2 = (countTrue rest - 1) / 2 + 1 := by omega
          have hmod : (countTrue rest + 1) % 2 = (countTrue rest - 1) % 2 := by omega
          rw [hdiv, hmod, Nat.pow_succ]
          have hcomm : 10 * (10 ^ ((countTrue rest - 1) / 2) * 3 ^ ((countTrue rest - 1) % 2)) =
              10 ^ ((countTrue rest - 1) / 2) * 10 * 3 ^ ((countTrue rest - 1) % 2) := by
            rw [← Nat.mul_assoc, Nat.mul_comm 10]
          exact hcomm
      · intro p _
        simp only [genMask, List.length_map, countTrue]
        have hsub : countTrue rest + 1 - 1 = countTrue rest := by omega
        rw [hsub]
        exact ih0

def evenSum : List (List Bool) → Nat
  | [] => 0
  | m :: ms => (match countTrue m % 2 with | 0 => 10 ^ (countTrue m / 2) | _ => 0) + evenSum ms

def oddSum : List (List Bool) → Nat
  | [] => 0
  | m :: ms => (match countTrue m % 2 with | 1 => 10 ^ (countTrue m / 2) | _ => 0) + oddSum ms

theorem sum_maskWeight_eq :
    ∀ L : List (List Bool),
      (L.map maskWeight).sum = evenSum L + 3 * oddSum L
  | [] => rfl
  | m :: ms => by
      have ih := sum_maskWeight_eq ms
      simp only [List.map_cons, List.sum_cons, evenSum, oddSum, maskWeight]
      have hmod : countTrue m % 2 = 0 ∨ countTrue m % 2 = 1 := by omega
      cases hmod with
      | inl h0 =>
        rw [h0, ih]
        change 10 ^ (countTrue m / 2) * 1 + (evenSum ms + 3 * oddSum ms) =
          (10 ^ (countTrue m / 2) + evenSum ms) + 3 * (0 + oddSum ms)
        rw [Nat.mul_one, Nat.zero_add, Nat.add_assoc]
      | inr h1 =>
        rw [h1, ih]
        change 10 ^ (countTrue m / 2) * 3 + (evenSum ms + 3 * oddSum ms) =
          (0 + evenSum ms) + 3 * (10 ^ (countTrue m / 2) + oddSum ms)
        rw [Nat.zero_add, Nat.mul_add, Nat.mul_comm (10 ^ (countTrue m / 2)) 3, Nat.add_left_comm]

theorem evenSum_append (L1 L2 : List (List Bool)) :
    evenSum (L1 ++ L2) = evenSum L1 + evenSum L2 := by
  induction L1 with
  | nil => simp [evenSum]
  | cons m ms ih => simp [evenSum, ih]; omega

theorem oddSum_append (L1 L2 : List (List Bool)) :
    oddSum (L1 ++ L2) = oddSum L1 + oddSum L2 := by
  induction L1 with
  | nil => simp [oddSum]
  | cons m ms ih => simp [oddSum, ih]; omega

theorem evenSum_map_false (L : List (List Bool)) :
    evenSum (L.map (fun m => false :: m)) = evenSum L := by
  induction L with
  | nil => rfl
  | cons m ms ih => simp [evenSum, countTrue, ih]

theorem oddSum_map_false (L : List (List Bool)) :
    oddSum (L.map (fun m => false :: m)) = oddSum L := by
  induction L with
  | nil => rfl
  | cons m ms ih => simp [oddSum, countTrue, ih]

theorem evenSum_map_true (L : List (List Bool)) :
    evenSum (L.map (fun m => true :: m)) = 10 * oddSum L := by
  induction L with
  | nil => simp [evenSum, oddSum]
  | cons m ms ih =>
      simp only [List.map_cons, evenSum, oddSum, countTrue, ih]
      have hmod : countTrue m % 2 = 0 ∨ countTrue m % 2 = 1 := by omega
      cases hmod with
      | inl h0 =>
        have h1 : (countTrue m + 1) % 2 = 1 := by omega
        rw [h0, h1]; simp
      | inr h1 =>
        have h0 : (countTrue m + 1) % 2 = 0 := by omega
        have hd : (countTrue m + 1) / 2 = countTrue m / 2 + 1 := by omega
        rw [h0, h1, hd]
        change 10 ^ (countTrue m / 2 + 1) + 10 * oddSum ms =
          10 * (10 ^ (countTrue m / 2) + oddSum ms)
        rw [Nat.pow_succ, Nat.mul_add, Nat.mul_comm (10 ^ (countTrue m / 2)) 10]

theorem oddSum_map_true (L : List (List Bool)) :
    oddSum (L.map (fun m => true :: m)) = evenSum L := by
  induction L with
  | nil => rfl
  | cons m ms ih =>
      simp only [List.map_cons, evenSum, oddSum, countTrue, ih]
      have hmod : countTrue m % 2 = 0 ∨ countTrue m % 2 = 1 := by omega
      cases hmod with
      | inl h0 =>
        have h1 : (countTrue m + 1) % 2 = 1 := by omega
        have hd : (countTrue m + 1) / 2 = countTrue m / 2 := by omega
        rw [h0, h1, hd]; rfl
      | inr h1 =>
        have h0 : (countTrue m + 1) % 2 = 0 := by omega
        rw [h0, h1]; simp

theorem allMasks_sums (N : Nat) :
    evenSum (allMasks N) = zsqrt10A N ∧ oddSum (allMasks N) = zsqrt10B N := by
  induction N with
  | zero => simp [allMasks, evenSum, oddSum, countTrue, zsqrt10A_zero, zsqrt10B_zero]
  | succ n ih =>
      rcases ih with ⟨iha, ihb⟩
      simp only [allMasks, evenSum_append, oddSum_append, evenSum_map_false, oddSum_map_false,
        evenSum_map_true, oddSum_map_true, zsqrt10A_succ, zsqrt10B_succ, iha, ihb]
      exact ⟨trivial, Nat.add_comm _ _⟩

theorem liftWords_length (N : Nat) : (liftWords N).length = binomCap N := by
  unfold liftWords binomCap
  rw [flatMap_len_eq]
  have hmap : (allMasks N).map (fun m => (genMask none m).length) = (allMasks N).map maskWeight := by
    apply List.map_congr_left
    intro m _
    exact (genMask_len_both m).1
  rw [hmap, sum_maskWeight_eq, (allMasks_sums N).1, (allMasks_sums N).2]

/-- CONSTRUCTIVE MASTER THEOREM: For EVERY N : Nat, there is an explicitly constructed
    independent set in bar(C_7)^{boxtimes 2N} of exact size `binomCap N = a_N + 3 * b_N`! -/
def liftCode (N : Nat) : IndepCode (2 * N) (binomCap N) where
  word := fun i k =>
    let w := (liftWords N)[i.val]'(by rw [liftWords_length]; exact i.isLt)
    w[k.val]'(by rw [liftWords_word_len N w (List.getElem_mem ..)]; exact k.isLt)
  pairwise_nonadj := by
    intro i j hij
    have hpw := liftWords_pairwise_nonadj N
    have hi : i.val < (liftWords N).length := by rw [liftWords_length]; exact i.isLt
    have hj : j.val < (liftWords N).length := by rw [liftWords_length]; exact j.isLt
    have hneq : i.val ≠ j.val := fun h => hij (Fin.ext h)
    have hlt_or : i.val < j.val ∨ j.val < i.val := by omega
    have hna : wordNonAdj ((liftWords N)[i.val]'hi) ((liftWords N)[j.val]'hj) := by
      cases hlt_or with
      | inl hlt => exact (List.pairwise_iff_getElem.mp hpw) i.val j.val hi hj hlt
      | inr hgt => exact wordNonAdj_symm ((List.pairwise_iff_getElem.mp hpw) j.val i.val hj hi hgt)
    exact wordNonAdj_to_fin
      (liftWords_word_len N _ (List.getElem_mem ..))
      (liftWords_word_len N _ (List.getElem_mem ..))
      hna

/-! ### 5. Exact Finite-Power Record Certificates (Pure Kernel Verification) -/

theorem binomCap_4_eq : binomCap 4 = 293 := by decide
theorem binomCap_8_eq : binomCap 8 = 87785 := by decide

/-- Explicit verified 293-code in bar(C_7)^8 (strictly beats Bohman-Holzman 17^2 = 289!). -/
def bar_c7_d8_293 : IndepCode 8 293 :=
  binomCap_4_eq ▸ liftCode 4

theorem bar_c7_d8_beats_bh : 293 > 17 ^ 2 := by decide

/-- Explicit verified 87,785-code in bar(C_7)^16. -/
def bar_c7_d16_87785 : IndepCode 16 87785 :=
  binomCap_8_eq ▸ liftCode 8

/-- Exact integer proof that 87,785^(1/16) > 35^(1/5) (beats Zhu 2024 / Tomar 2026 at finite power d=16!). -/
theorem bar_c7_d16_beats_tomar_35_fifth : 87785 ^ 5 > 35 ^ 16 := by decide

/-! ### 6. Exact Constructive All-N Asymptotic Lower Bound: Theta(bar(C_7)) >= sqrt(1 + sqrt(10)) -/

/-- Exact positive cone in Z[sqrt(10)] for x + y * sqrt(10) >= 0 (pure integer arithmetic!). -/
def zsqrt10Nonneg (x y : Int) : Prop :=
  (0 ≤ x ∧ 0 ≤ y) ∨ (0 ≤ x ∧ y < 0 ∧ 10 * (y * y) ≤ x * x) ∨ (x < 0 ∧ 0 ≤ y ∧ x * x ≤ 10 * (y * y))

/-- Exact nonnegative quadratic-field product: if (a, b) has a >= 0, b >= 0 and
    (r_num, r_den) represents q^2 * (1 + sqrt(10)) - p^2 >= 0, then p^(2N) <= q^(2N) * (a_N + b_N * sqrt(10))! -/
theorem pow_le_zsqrt10 (p q : Nat)
    (hge : q * q ≤ p * p)
    (hbound : (p * p - q * q) * (p * p - q * q) ≤ 10 * q * q * q * q) :
    ∀ N : Nat,
      (p ^ (2 * N) : Nat) ≤ q ^ (2 * N) * zsqrt10A N ∨
      ((p ^ (2 * N) : Nat) - q ^ (2 * N) * zsqrt10A N) *
      ((p ^ (2 * N) : Nat) - q ^ (2 * N) * zsqrt10A N) ≤
      10 * (q ^ (2 * N) * zsqrt10B N) * (q ^ (2 * N) * zsqrt10B N) := by
  -- Use exact integer form: let D_N := (p^(2N) : Int) - (q^(2N) * a_N : Int) and E_N := (q^(2N) * b_N : Int).
  -- Actually prove the stronger unified Int inequality directly by induction on N:
  --   D_N <= 0  OR  D_N^2 <= 10 * E_N^2,
  -- equivalently:  ∀ N, ∀ k, ... even cleaner: prove for all N:
  --   Let u_N = (q^(2N) * a_N : Int), v_N = (q^(2N) * b_N : Int), r_N = (p^(2N) : Int).
  --   Then r_N <= u_N  ∨  (r_N - u_N)^2 <= 10 * v_N^2!
  -- Wait: if X := (u_N - r_N) + v_N * sqrt(10) >= 0, multiply by (q^2 + q^2*sqrt(10)) >= p^2 > 0!
  -- Check! In Z[sqrt(10)]:
  --   p^2 <= q^2 + q^2 * sqrt(10)  (by hbound!)
  --   (u_{N+1}, v_{N+1}) = (q^2, q^2) *_10 (u_N, v_N)  [since a_{N+1}=a_N+10 b_N, b_{N+1}=a_N+b_N]!
  --   (r_{N+1}, 0) = (p^2, 0) *_10 (r_N, 0)!
  --   Since 0 <= r_N <= u_N + v_N*sqrt(10) and 0 <= p^2 <= q^2 + q^2*sqrt(10):
  --     r_{N+1} = p^2 * r_N <= (q^2 + q^2*sqrt(10)) * (u_N + v_N*sqrt(10)) = u_{N+1} + v_{N+1}*sqrt(10)!
  -- We prove the exact 1-step multiplication inequality over Nat cleanly!
  intro N
  induction N with
  | zero =>
    left; simp [zsqrt10A, zsqrt10]
  | succ n ih =>
    let A : Nat := q ^ (2 * n) * zsqrt10A n
    let B : Nat := q ^ (2 * n) * zsqrt10B n
    let R : Nat := p ^ (2 * n)
    let P : Nat := p * p
    let Q : Nat := q * q
    have hR' : p ^ (2 * (n + 1)) = P * R := by
      have h1 : 2 * (n + 1) = 2 * n + 2 := by omega
      rw [h1, Nat.pow_add, Nat.pow_two, Nat.mul_comm]
    have hA' : q ^ (2 * (n + 1)) * zsqrt10A (n + 1) = Q * A + 10 * (Q * B) := by
      have h1 : 2 * (n + 1) = 2 * n + 2 := by omega
      rw [h1, Nat.pow_add, Nat.pow_two, zsqrt10A_succ]
      simp only [A, B, Q]
      rw [Nat.mul_add]
      congr 1
      · rw [Nat.mul_comm (q ^ (2 * n)), Nat.mul_assoc]
      · rw [Nat.mul_comm (q ^ (2 * n)), Nat.mul_assoc, Nat.mul_left_comm (q ^ (2 * n)),
            Nat.mul_left_comm (q * q)]
    have hB' : q ^ (2 * (n + 1)) * zsqrt10B (n + 1) = Q * A + Q * B := by
      have h1 : 2 * (n + 1) = 2 * n + 2 := by omega
      rw [h1, Nat.pow_add, Nat.pow_two, zsqrt10B_succ]
      simp only [A, B, Q]
      rw [Nat.mul_add]
      congr 1
      · rw [Nat.mul_comm (q ^ (2 * n)), Nat.mul_assoc]
      · rw [Nat.mul_comm (q ^ (2 * n)), Nat.mul_assoc]
    rw [hR', hA', hB']
    cases Nat.decLe (P * R) (Q * A + 10 * (Q * B)) with
    | isTrue hle => exact Or.inl hle
    | isFalse hnotle =>
      right
      let d : Nat := P - Q
      have hPQ : P = Q + d := by omega
      have hd2 : d * d ≤ 10 * Q * Q := by
        simpa [d, P, Q, Nat.mul_assoc] using hbound
      cases ih with
      | inl hRA =>
        have hstep : P * R - (Q * A + 10 * (Q * B)) ≤ d * A := by
          have h1 : P * R ≤ P * A := Nat.mul_le_mul_left P hRA
          have h2 : P * A = Q * A + d * A := by rw [hPQ, Nat.add_mul]
          omega
        have hsq1 : (P * R - (Q * A + 10 * (Q * B))) * (P * R - (Q * A + 10 * (Q * B))) ≤
            (d * A) * (d * A) := Nat.mul_le_mul hstep hstep
        have hsq2 : (d * A) * (d * A) ≤ 10 * (Q * A) * (Q * A) := by
          have hre1 : (d * A) * (d * A) = (d * d) * (A * A) := by
            simp only [Nat.mul_assoc, Nat.mul_left_comm]
          have hre2 : 10 * (Q * A) * (Q * A) = (10 * Q * Q) * (A * A) := by
            simp only [Nat.mul_assoc, Nat.mul_left_comm]
          rw [hre1, hre2]
          exact Nat.mul_le_mul_right (A * A) hd2
        have hsq3 : 10 * (Q * A) * (Q * A) ≤ 10 * (Q * A + Q * B) * (Q * A + Q * B) := by
          have hleQA : Q * A ≤ Q * A + Q * B := Nat.le_add_right _ _
          exact Nat.mul_le_mul (Nat.mul_le_mul_left 10 hleQA) hleQA
        exact Nat.le_trans hsq1 (Nat.le_trans hsq2 hsq3)
      | inr hRB =>
        let e : Nat := R - A
        have hRAe : R ≤ A + e := by omega
        have he2 : e * e ≤ 10 * B * B := by
          simpa [e, A, B, R, Nat.mul_assoc] using hRB
        have hde_sq : (d * e) * (d * e) ≤ (10 * (Q * B)) * (10 * (Q * B)) := by
          have h1 : (d * e) * (d * e) = (d * d) * (e * e) := by
            rw [Nat.mul_assoc, Nat.mul_left_comm e d, ← Nat.mul_assoc]
          have h2 : (10 * (Q * B)) * (10 * (Q * B)) = (10 * Q * Q) * (10 * B * B) := by
            simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
          rw [h1, h2]
          exact Nat.mul_le_mul hd2 he2
        have hde : d * e ≤ 10 * (Q * B) := by
          cases Nat.decLe (d * e) (10 * (Q * B)) with
          | isTrue h => exact h
          | isFalse hgt =>
            have hlt : 10 * (Q * B) < d * e := by omega
            have hstrict : (10 * (Q * B)) * (10 * (Q * B)) < (d * e) * (d * e) :=
              Nat.mul_lt_mul_of_lt_of_lt hlt hlt
            omega
        have hPR_le : P * R ≤ Q * A + d * A + Q * e + d * e := by
          have h1 : P * R ≤ P * (A + e) := Nat.mul_le_mul_left P hRAe
          have h2 : P * (A + e) = Q * A + d * A + Q * e + d * e := by
            rw [hPQ, Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
          omega
        have hdiff : P * R - (Q * A + 10 * (Q * B)) ≤ d * A + Q * e := by omega
        have hsq_diff :
            (P * R - (Q * A + 10 * (Q * B))) * (P * R - (Q * A + 10 * (Q * B))) ≤
            (d * A + Q * e) * (d * A + Q * e) := Nat.mul_le_mul hdiff hdiff
        have hexp_lhs :
            (d * A + Q * e) * (d * A + Q * e) =
            (d * d) * (A * A) + 2 * (Q * A * (d * e)) + (Q * Q) * (e * e) := by
          have t1 : (d * A) * (d * A) = (d * d) * (A * A) := by
            simp only [Nat.mul_assoc, Nat.mul_left_comm]
          have t2 : (d * A) * (Q * e) = Q * A * (d * e) := by
            simp only [Nat.mul_assoc, Nat.mul_left_comm]
          have t3 : (Q * e) * (d * A) = Q * A * (d * e) := by
            simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
          have t4 : (Q * e) * (Q * e) = (Q * Q) * (e * e) := by
            simp only [Nat.mul_assoc, Nat.mul_left_comm]
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, t1, t2, t3, t4]
          omega
        have hexp_rhs :
            10 * (Q * A + Q * B) * (Q * A + Q * B) =
            (10 * Q * Q) * (A * A) + 2 * (Q * A * (10 * (Q * B))) + (Q * Q) * (10 * B * B) := by
          have s1 : 10 * (Q * A) * (Q * A) = (10 * Q * Q) * (A * A) := by
            simp only [Nat.mul_assoc, Nat.mul_left_comm]
          have s2 : 10 * (Q * A) * (Q * B) = Q * A * (10 * (Q * B)) := by
            simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
          have s3 : 10 * (Q * B) * (Q * A) = Q * A * (10 * (Q * B)) := by
            simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
          have s4 : 10 * (Q * B) * (Q * B) = (Q * Q) * (10 * B * B) := by
            simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
          rw [Nat.mul_add 10, Nat.add_mul, Nat.mul_add, Nat.mul_add, s1, s2, s3, s4]
          omega
        have hterm1 : (d * d) * (A * A) ≤ (10 * Q * Q) * (A * A) := Nat.mul_le_mul_right _ hd2
        have hterm2 : 2 * (Q * A * (d * e)) ≤ 2 * (Q * A * (10 * (Q * B))) :=
          Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left (Q * A) hde)
        have hterm3 : (Q * Q) * (e * e) ≤ (Q * Q) * (10 * B * B) := Nat.mul_le_mul_left _ he2
        rw [hexp_rhs]
        exact Nat.le_trans hsq_diff (by rw [hexp_lhs]; omega)

/-- ASYMPTOTIC CAPACITY LOWER BOUND THEOREM (100% Pure Constructive over Nat!):
    For EVERY rational p/q <= sqrt(1 + sqrt(10)) (i.e. (p^2 - q^2)^2 <= 10 * q^4) and EVERY N : Nat,
    our explicitly constructed independent set `liftCode N` in bar(C_7)^{boxtimes 2N} satisfies:
        9 * p^(2N) <= 10 * q^(2N) * binomCap N
    (Taking (2N)-th roots as N -> infinity yields Theta(bar(C_7)) >= p/q for all p/q <= sqrt(1 + sqrt(10))!) -/
theorem asymptotic_capacity_lower_bound (p q : Nat)
    (hge : q * q ≤ p * p)
    (hbound : (p * p - q * q) * (p * p - q * q) ≤ 10 * q * q * q * q)
    (N : Nat) :
    9 * p ^ (2 * N) ≤ 10 * q ^ (2 * N) * binomCap N := by
  have hmain := pow_le_zsqrt10 p q hge hbound N
  unfold binomCap
  cases hmain with
  | inl hle =>
    -- p^(2N) <= q^(2N) * a_N ==> 9 * p^(2N) <= 10 * q^(2N) * (a_N + 3 * b_N)!
    have h1 : 9 * p ^ (2 * N) ≤ 9 * (q ^ (2 * N) * zsqrt10A N) := Nat.mul_le_mul_left 9 hle
    have h2 : 9 * (q ^ (2 * N) * zsqrt10A N) ≤ 10 * q ^ (2 * N) * (zsqrt10A N + 3 * zsqrt10B N) := by
      rw [Nat.mul_add, Nat.mul_assoc 10]
      have h3 : 9 * (q ^ (2 * N) * zsqrt10A N) ≤ 10 * (q ^ (2 * N) * zsqrt10A N) :=
        Nat.mul_le_mul_right _ (by decide)
      omega
    exact Nat.le_trans h1 h2
  | inr hsq =>
    -- (p^(2N) - q^(2N)*a_N)^2 <= 10 * (q^(2N)*b_N)^2
    -- Since 9 * 10 = 90 <= 100 = 10^2:
    --   (9 * (p^(2N) - q^(2N)*a_N))^2 <= 810 * (q^(2N)*b_N)^2 <= 900 * (q^(2N)*b_N)^2 = (30 * q^(2N)*b_N)^2
    --   ==>  9 * (p^(2N) - q^(2N)*a_N) <= 30 * q^(2N) * b_N
    --   ==>  9 * p^(2N) <= 9 * q^(2N) * a_N + 30 * q^(2N) * b_N <= 10 * q^(2N) * (a_N + 3 * b_N)!!
    let X := p ^ (2 * N) - q ^ (2 * N) * zsqrt10A N
    let Y := q ^ (2 * N) * zsqrt10B N
    have h9X : 9 * X ≤ 30 * Y := by
      cases Nat.decLe (9 * X) (30 * Y) with
      | isTrue h => exact h
      | isFalse hgt =>
        have hlt : 30 * Y < 9 * X := by omega
        have hst : (30 * Y) * (30 * Y) < (9 * X) * (9 * X) := Nat.mul_lt_mul_of_lt_of_lt hlt hlt
        have hlhs : (9 * X) * (9 * X) = 81 * (X * X) := by
          simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        have hrhs : (30 * Y) * (30 * Y) = 900 * (Y * Y) := by
          simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        have h81 : 81 * (X * X) ≤ 81 * (10 * Y * Y) := Nat.mul_le_mul_left 81 hsq
        have h810 : 81 * (10 * Y * Y) = 810 * (Y * Y) := by
          simp only [Nat.mul_assoc, Nat.mul_comm]
        omega
    have hfin : 9 * p ^ (2 * N) ≤ 9 * (q ^ (2 * N) * zsqrt10A N) + 30 * Y := by omega
    have hrhs : 10 * q ^ (2 * N) * (zsqrt10A N + 3 * zsqrt10B N) =
        10 * (q ^ (2 * N) * zsqrt10A N) + 30 * Y := by
      simp only [Y]
      rw [Nat.mul_add]
      congr 1
      · rw [Nat.mul_assoc]
      · simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    rw [hrhs]
    have h910 : 9 * (q ^ (2 * N) * zsqrt10A N) ≤ 10 * (q ^ (2 * N) * zsqrt10A N) :=
      Nat.mul_le_mul_right _ (by decide)
    omega

/-- Concrete 10-decimal-digit instantiation: Theta(bar(C_7)) >= 2.0401660864! -/
theorem concrete_decimal_bound (N : Nat) :
    9 * 20401660864 ^ (2 * N) ≤ 10 * 10000000000 ^ (2 * N) * binomCap N :=
  asymptotic_capacity_lower_bound 20401660864 10000000000 (by decide) (by decide) N

end CertBarC7WorldRecord

-- Strict axiom audit (must be ZERO Classical.choice, ZERO sorryAx, ZERO Lean.ofReduceBool!)
#print axioms CertBarC7WorldRecord.w3_in_q24
#print axioms CertBarC7WorldRecord.w3_pairwise_nonadj
#print axioms CertBarC7WorldRecord.w10_in_q24_fst
#print axioms CertBarC7WorldRecord.w10_in_q24_snd
#print axioms CertBarC7WorldRecord.w10_pairwise_nonadj
#print axioms CertBarC7WorldRecord.genMask
#print axioms CertBarC7WorldRecord.genMask_len_both
#print axioms CertBarC7WorldRecord.allMasks_nodup
#print axioms CertBarC7WorldRecord.liftWords_pairwise_nonadj
#print axioms CertBarC7WorldRecord.liftWords_length
#print axioms CertBarC7WorldRecord.liftCode
#print axioms CertBarC7WorldRecord.bar_c7_d8_293
#print axioms CertBarC7WorldRecord.bar_c7_d8_beats_bh
#print axioms CertBarC7WorldRecord.bar_c7_d16_87785
#print axioms CertBarC7WorldRecord.bar_c7_d16_beats_tomar_35_fifth
#print axioms CertBarC7WorldRecord.asymptotic_capacity_lower_bound
#print axioms CertBarC7WorldRecord.concrete_decimal_bound
