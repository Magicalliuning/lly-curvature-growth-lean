module

public import LLYCurvatureGrowth.OrderedTree
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Nat.Factorial.Basic

public section

namespace LLYCurvatureGrowth

noncomputable section

/-! ### Elementary binomial / exponential growth bounds -/

lemma choose_le_pow_self (n k : ℕ) : n.choose k ≤ n ^ k := by
  have h1 : k.factorial * n.choose k = n.descFactorial k :=
    (Nat.descFactorial_eq_factorial_mul_choose n k).symm
  have h2 : n.descFactorial k ≤ n ^ k := Nat.descFactorial_le_pow n k
  have h3 : 1 ≤ k.factorial := Nat.factorial_pos k
  have h4 : n.choose k ≤ k.factorial * n.choose k := Nat.le_mul_of_pos_left _ h3
  exact le_trans h4 (h1 ▸ h2)

lemma pow_le_two_pow_mul_descFactorial (r m : ℕ) (hr : 2 * m ≤ r) :
    r ^ m ≤ 2 ^ m * r.descFactorial m := by
  suffices h : ∀ k : ℕ, k ≤ m → r ^ k ≤ 2 ^ k * r.descFactorial k from h m (le_refl m)
  intro k
  induction k with
  | zero => intro _; simp
  | succ j ih =>
    intro hjm
    have h1 := ih (by omega)
    rw [pow_succ, pow_succ, Nat.descFactorial_succ]
    have hfac : r ≤ 2 * (r - j) := by omega
    calc r ^ j * r
        ≤ (2 ^ j * r.descFactorial j) * (2 * (r - j)) := Nat.mul_le_mul h1 hfac
      _ = 2 ^ j * 2 * ((r - j) * r.descFactorial j) := by ring

/-- Explicit existence of `r_d ≥ 1` with `C(r_d + 2d + 1, 2d + 1) < (1 + 1 / d)^r_d`. -/
lemma exists_rd_growth (d : ℕ) (hd : 2 ≤ d) :
    ∃ r_d : ℕ, 1 ≤ r_d ∧
      (((r_d + 2 * d + 1).choose (2 * d + 1) : ℕ) : ℝ) < (1 + 1 / (d : ℝ)) ^ r_d := by
  set m : ℕ := 2 * d + 2
  set r : ℕ := max (2 * m) (m.factorial * (4 * d) ^ m + 1)
  have hr1 : 1 ≤ r := by
    have : 2 * m ≤ r := le_max_left _ _
    omega
  have hr2m : 2 * m ≤ r := le_max_left _ _
  have hr_big : m.factorial * (4 * d) ^ m < r := by
    have : m.factorial * (4 * d) ^ m + 1 ≤ r := le_max_right _ _
    omega
  refine ⟨r, hr1, ?_⟩
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  -- Lower bound `(1 + 1/d)^r ≥ C(r, m) * (1/d)^m` via binomial theorem.
  have hbinom : ((r.choose m : ℕ) : ℝ) * (1 / (d : ℝ)) ^ m ≤ (1 + 1 / (d : ℝ)) ^ r := by
    rw [add_comm, add_pow]
    have hmem : m ∈ Finset.range (r + 1) := Finset.mem_range.mpr (by omega)
    have hsingle := Finset.single_le_sum
      (f := fun j => (1 / (d : ℝ)) ^ j * (1 : ℝ) ^ (r - j) * (r.choose j : ℝ))
      (fun j _ => by positivity) hmem
    simpa [one_pow, mul_one, mul_comm] using hsingle
  -- Compare `(r + 2d + 1).choose (2d + 1)` with `C(r, m) * (1/d)^m`.
  have hup_nat : (r + 2 * d + 1).choose (2 * d + 1) ≤ (2 * r) ^ (m - 1) := by
    calc (r + 2 * d + 1).choose (2 * d + 1)
        ≤ (r + 2 * d + 1) ^ (2 * d + 1) := choose_le_pow_self _ _
      _ ≤ (2 * r) ^ (m - 1) := by
          have hm1 : 2 * d + 1 = m - 1 := by omega
          rw [hm1]
          exact Nat.pow_le_pow_left (by omega) _
  have hlo_nat : r ^ m ≤ 2 ^ m * m.factorial * r.choose m := by
    have h1 := pow_le_two_pow_mul_descFactorial r m hr2m
    rw [Nat.descFactorial_eq_factorial_mul_choose] at h1
    linarith
  have hstrict_nat : (2 * r) ^ (m - 1) * (2 ^ m * m.factorial * d ^ m) < r ^ m := by
    have hpow_r : r ^ m = r * r ^ (m - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ m by omega), pow_succ, mul_comm]
    have h2pow : 2 ^ (m - 1) * 2 ^ m ≤ 4 ^ m := by
      have h1 : 2 ^ (m - 1) * 2 ^ m = 2 ^ (2 * m - 1) := by
        rw [← pow_add]; congr 1; omega
      have h2 : 4 ^ m = 2 ^ (2 * m) := by
        calc 4 ^ m = (2 ^ 2) ^ m := by norm_num
          _ = 2 ^ (2 * m) := by rw [← pow_mul]
      rw [h1, h2]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have hcoef : 2 ^ (m - 1) * (2 ^ m * m.factorial * d ^ m) ≤ m.factorial * (4 * d) ^ m := by
      rw [mul_pow]
      calc 2 ^ (m - 1) * (2 ^ m * m.factorial * d ^ m)
          = m.factorial * ((2 ^ (m - 1) * 2 ^ m) * d ^ m) := by ring
        _ ≤ m.factorial * (4 ^ m * d ^ m) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h2pow)
    have hrpow_pos : 0 < r ^ (m - 1) := by positivity
    calc (2 * r) ^ (m - 1) * (2 ^ m * m.factorial * d ^ m)
        = (2 ^ (m - 1) * (2 ^ m * m.factorial * d ^ m)) * r ^ (m - 1) := by
            rw [mul_pow]; ring
      _ ≤ (m.factorial * (4 * d) ^ m) * r ^ (m - 1) := Nat.mul_le_mul_right _ hcoef
      _ < r * r ^ (m - 1) := Nat.mul_lt_mul_of_pos_right hr_big hrpow_pos
      _ = r ^ m := hpow_r.symm
  have hstrict_real :
      (((r + 2 * d + 1).choose (2 * d + 1) : ℕ) : ℝ) <
      ((r.choose m : ℕ) : ℝ) * (1 / (d : ℝ)) ^ m := by
    have h1 : (((r + 2 * d + 1).choose (2 * d + 1) : ℕ) : ℝ) * ((2 ^ m * m.factorial * d ^ m : ℕ) : ℝ) <
        ((r.choose m : ℕ) : ℝ) * ((2 ^ m * m.factorial : ℕ) : ℝ) := by
      have hnat : (r + 2 * d + 1).choose (2 * d + 1) * (2 ^ m * m.factorial * d ^ m) <
          r.choose m * (2 ^ m * m.factorial) := by
        calc (r + 2 * d + 1).choose (2 * d + 1) * (2 ^ m * m.factorial * d ^ m)
            ≤ (2 * r) ^ (m - 1) * (2 ^ m * m.factorial * d ^ m) := Nat.mul_le_mul_right _ hup_nat
          _ < r ^ m := hstrict_nat
          _ ≤ 2 ^ m * m.factorial * r.choose m := hlo_nat
          _ = r.choose m * (2 ^ m * m.factorial) := by ring
      exact_mod_cast hnat
    have hfac_pos : (0 : ℝ) < ((2 ^ m * m.factorial : ℕ) : ℝ) := by
      exact_mod_cast (Nat.mul_pos (by positivity) (Nat.factorial_pos m))
    have hdp_pos : (0 : ℝ) < (d : ℝ) ^ m := by positivity
    have hcast_eq : ((2 ^ m * m.factorial * d ^ m : ℕ) : ℝ) =
        ((2 ^ m * m.factorial : ℕ) : ℝ) * (d : ℝ) ^ m := by push_cast; ring
    rw [hcast_eq] at h1
    rw [one_div, inv_pow, ← div_eq_mul_inv, lt_div_iff₀ hdp_pos]
    have h2 : (((r + 2 * d + 1).choose (2 * d + 1) : ℕ) : ℝ) * (d : ℝ) ^ m *
        ((2 ^ m * m.factorial : ℕ) : ℝ) <
        ((r.choose m : ℕ) : ℝ) * ((2 ^ m * m.factorial : ℕ) : ℝ) := by linarith
    exact lt_of_mul_lt_mul_right h2 (le_of_lt hfac_pos)
  exact lt_of_lt_of_le hstrict_real hbinom

/-- Elementary bound `C(t + k - 1, k - 1) ≤ (1 + t)^(k - 1)` for all `t, k`. -/
lemma choose_add_le_pow (t m : ℕ) : (t + m).choose m ≤ (1 + t) ^ m := by
  induction m generalizing t with
  | zero => simp
  | succ q ih =>
    have hmul : (q + 1) * (t + (q + 1)).choose (q + 1) = (t + q + 1) * (t + q).choose q := by
      have h := Nat.add_one_mul_choose_eq (t + q) q
      have h1 : t + (q + 1) = t + q + 1 := by omega
      rw [h1]; linarith
    have hstep : (t + q + 1) * (t + q).choose q ≤ (q + 1) * (1 + t) ^ (q + 1) := by
      have h1 : t + q + 1 ≤ (q + 1) * (1 + t) := by
        have : (q + 1) * (1 + t) = q + 1 + q * t + t := by ring
        omega
      calc (t + q + 1) * (t + q).choose q
          ≤ ((q + 1) * (1 + t)) * (1 + t) ^ q := Nat.mul_le_mul h1 (ih t)
        _ = (q + 1) * (1 + t) ^ (q + 1) := by rw [pow_succ]; ring
    have hpos : 0 < q + 1 := by omega
    exact Nat.le_of_mul_le_mul_left (hmul.trans_le hstep) hpos

/-! ### Lemma 3.1: Partition into at most `M_d` rooted pieces -/

/-- Double counting upward edges between sphere `i` and sphere `i + 1` inside a parent-closed set `F`. -/
lemma sum_childCountIn_sphere_eq_sum_parentCount_next {V : Type} {G : SimpleGraph V}
    [∀ v : V, Fintype (G.neighborSet v)] (hconn : G.Connected) (o : V)
    {F : Set V} [DecidablePred (· ∈ F)] (hF : IsParentClosed G o F) (i : ℕ) :
    (∑ u ∈ (sphere_finite hconn o i).toFinset.filter (· ∈ F), childCountIn G o F u) =
    (∑ w ∈ (sphere_finite hconn o (i + 1)).toFinset.filter (· ∈ F), parentCount G o w) := by
  classical
  set A := (sphere_finite hconn o i).toFinset.filter (· ∈ F)
  set B := (sphere_finite hconn o (i + 1)).toFinset.filter (· ∈ F)
  have hL : (∑ u ∈ A, childCountIn G o F u) =
      ∑ u ∈ A, ∑ w ∈ B, if G.Adj u w then 1 else 0 := by
    apply Finset.sum_congr rfl
    intro u hu
    have hu_dist : G.dist o u = i := by
      have := (Finset.mem_filter.mp hu).1
      rw [Set.Finite.mem_toFinset] at this; exact this
    unfold childCountIn
    have hbij : (Finset.univ.filter fun z : G.neighborSet u => G.dist o z.1 = G.dist o u + 1 ∧ z.1 ∈ F).card =
        (B.filter fun w => G.Adj u w).card := by
      refine Finset.card_bij (fun z _ => z.1)
        (fun z hz => by
          have hz' := (Finset.mem_filter.mp hz).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_, hz'.2⟩, z.2⟩
          rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, ← hu_dist]; exact hz'.1)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun w hw => by
          have hw1 := (Finset.mem_filter.mp hw).1
          have hw_adj := (Finset.mem_filter.mp hw).2
          have hwF := (Finset.mem_filter.mp hw1).2
          have hw_dist : G.dist o w = i + 1 := by
            have := (Finset.mem_filter.mp hw1).1; rw [Set.Finite.mem_toFinset] at this; exact this
          exact ⟨⟨w, hw_adj⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hu_dist]; exact hw_dist, hwF⟩, rfl⟩)
    convert hbij.trans (Finset.card_filter _ _)
  have hR : (∑ w ∈ B, parentCount G o w) =
      ∑ w ∈ B, ∑ u ∈ A, if G.Adj w u then 1 else 0 := by
    apply Finset.sum_congr rfl
    intro w hw
    have hw_dist : G.dist o w = i + 1 := by
      have := (Finset.mem_filter.mp hw).1
      rw [Set.Finite.mem_toFinset] at this; exact this
    have hwF : w ∈ F := (Finset.mem_filter.mp hw).2
    unfold parentCount
    have hbij : (Finset.univ.filter fun z : G.neighborSet w => G.dist o z.1 + 1 = G.dist o w).card =
        (A.filter fun u => G.Adj w u).card := by
      refine Finset.card_bij (fun z _ => z.1)
        (fun z hz => by
          have hz' := (Finset.mem_filter.mp hz).2
          have hzF : z.1 ∈ F := hF w hwF z.1 z.2 hz'
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_, hzF⟩, z.2⟩
          rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]; omega)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun u hu => by
          have hu1 := (Finset.mem_filter.mp hu).1
          have hu_adj := (Finset.mem_filter.mp hu).2
          have hu_dist : G.dist o u = i := by
            have := (Finset.mem_filter.mp hu1).1; rw [Set.Finite.mem_toFinset] at this; exact this
          exact ⟨⟨u, hu_adj⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩, rfl⟩)
    rw [hbij, Finset.card_filter]
  rw [hL, hR, Finset.sum_comm]
  apply Finset.sum_congr rfl; intro w _
  apply Finset.sum_congr rfl; intro u _
  simp only [G.adj_comm]

/-- Key root-finding claim of Lemma 3.1: every nonempty parent-closed `F` contains a vertex `v`
with `dist o v < r_d` and `m_F(v) ≤ a_v`. -/
lemma exists_good_root (d : ℕ) (hd : 2 ≤ d)
    (r_d : ℕ) (_hrd1 : 1 ≤ r_d)
    (hrd : (((r_d + 2 * d + 1).choose (2 * d + 1) : ℕ) : ℝ) < (1 + 1 / (d : ℝ)) ^ r_d)
    {V : Type} {G : SimpleGraph V} [∀ v : V, Fintype (G.neighborSet v)]
    (hconn : G.Connected)
    (hdeg : ∀ v : V, Fintype.card (G.neighborSet v) ≤ d)
    (hcurv : HasNonnegLLY G) (o : V)
    {F : Set V} (hF : IsParentClosed G o F) (hne : F.Nonempty) :
    ∃ v ∈ F, G.dist o v < r_d ∧ childCountIn G o F v ≤ parentCount G o v := by
  classical
  by_contra hall
  push Not at hall
  set T : ℕ → Finset V := fun i => (ball_finite hconn o i).toFinset.filter (· ∈ F)
  set A : ℕ → Finset V := fun i => (sphere_finite hconn o i).toFinset.filter (· ∈ F)
  have hT_split : ∀ i : ℕ, T (i + 1) = T i ∪ A (i + 1) ∧ Disjoint (T i) (A (i + 1)) := by
    intro i
    constructor
    · ext x
      simp only [T, A, Finset.mem_union, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hle, hxF⟩
        by_cases h : G.dist o x ≤ i
        · exact Or.inl ⟨h, hxF⟩
        · exact Or.inr ⟨by omega, hxF⟩
      · rintro (⟨h, hxF⟩ | ⟨h, hxF⟩) <;> exact ⟨by omega, hxF⟩
    · rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [T, A, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hx1 hx2
      omega
  have htele : ∀ i : ℕ,
      (∑ x ∈ T i, childCountIn G o F x) =
      (∑ x ∈ T i, parentCount G o x) + (∑ w ∈ A (i + 1), parentCount G o w) := by
    intro i
    induction i with
    | zero =>
      have hT0 : T 0 = A 0 := by
        ext x
        simp only [T, A, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Nat.le_zero]
      have hpar0 : ∑ x ∈ A 0, parentCount G o x = 0 := by
        apply Finset.sum_eq_zero; intro x hx
        have hxd : G.dist o x = 0 := by
          have := (Finset.mem_filter.mp hx).1; rw [Set.Finite.mem_toFinset] at this; exact this
        unfold parentCount
        rw [Finset.card_eq_zero]; ext z
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        omega
      rw [hT0, hpar0, zero_add]
      exact sum_childCountIn_sphere_eq_sum_parentCount_next hconn o hF 0
    | succ m ih =>
      obtain ⟨hun, hdisj⟩ := hT_split m
      rw [hun, Finset.sum_union hdisj, Finset.sum_union hdisj, ih]
      have hnext := sum_childCountIn_sphere_eq_sum_parentCount_next hconn o hF (m + 1)
      change (∑ u ∈ A (m + 1), childCountIn G o F u) = (∑ w ∈ A (m + 1 + 1), parentCount G o w) at hnext
      linarith
  have hT_grow : ∀ i : ℕ, i ≤ r_d →
      (1 + 1 / (d : ℝ)) ^ i ≤ ((T i).card : ℝ) := by
    intro i
    induction i with
    | zero =>
      intro _
      simp only [pow_zero]
      have hoF : o ∈ F := parentClosed_mem_root hconn o hF hne
      have hoT : o ∈ T 0 := by
        simp [T, hoF]
      have hpos : 1 ≤ (T 0).card := Finset.card_pos.mpr ⟨o, hoT⟩
      exact_mod_cast hpos
    | succ m ih =>
      intro hm
      have h1 := ih (by omega)
      have hsum_ge : (T m).card + (∑ x ∈ T m, parentCount G o x) ≤
          ∑ x ∈ T m, childCountIn G o F x := by
        have hpt : ∀ x ∈ T m, 1 + parentCount G o x ≤ childCountIn G o F x := by
          intro x hx
          have hx' := Finset.mem_filter.mp hx
          have hxd : G.dist o x ≤ m := by rw [Set.Finite.mem_toFinset] at hx'; exact hx'.1
          have := hall x hx'.2 (by omega)
          omega
        calc (T m).card + (∑ x ∈ T m, parentCount G o x)
            = ∑ x ∈ T m, (1 + parentCount G o x) := by
                rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
          _ ≤ ∑ x ∈ T m, childCountIn G o F x := Finset.sum_le_sum hpt
      have hpar_le : (∑ w ∈ A (m + 1), parentCount G o w) ≤ d * (A (m + 1)).card := by
        calc (∑ w ∈ A (m + 1), parentCount G o w)
            ≤ ∑ _w ∈ A (m + 1), d := by
                apply Finset.sum_le_sum; intro w _
                calc parentCount G o w ≤ Fintype.card (G.neighborSet w) := by
                      unfold parentCount; exact Finset.card_filter_le _ _
                  _ ≤ d := hdeg w
          _ = d * (A (m + 1)).card := by
                rw [Finset.sum_const, smul_eq_mul, mul_comm]
      have hnat_step : (T m).card ≤ d * (A (m + 1)).card := by
        have hte := htele m
        omega
      have hcard_union : (T (m + 1)).card = (T m).card + (A (m + 1)).card := by
        obtain ⟨hun, hdisj⟩ := hT_split m
        rw [hun, Finset.card_union_of_disjoint hdisj]
      have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
      have hreal_step : ((T m).card : ℝ) / (d : ℝ) ≤ ((A (m + 1)).card : ℝ) := by
        rw [div_le_iff₀ hd_pos]
        have : ((T m).card : ℝ) ≤ (d : ℝ) * ((A (m + 1)).card : ℝ) := by exact_mod_cast hnat_step
        linarith
      have hreal_union : (1 + 1 / (d : ℝ)) * ((T m).card : ℝ) ≤ ((T (m + 1)).card : ℝ) := by
        rw [hcard_union, Nat.cast_add]
        have : (1 + 1 / (d : ℝ)) * ((T m).card : ℝ) = ((T m).card : ℝ) + ((T m).card : ℝ) / (d : ℝ) := by ring
        linarith
      rw [pow_succ, mul_comm]
      have hbase_nn : (0 : ℝ) ≤ 1 + 1 / (d : ℝ) := by positivity
      exact le_trans (mul_le_mul_of_nonneg_left h1 hbase_nn) hreal_union
  have hlower := hT_grow r_d (le_refl r_d)
  have hrough := (lly_rough_sphere_and_ball_bounds_proof d hd G hconn hdeg hcurv o).2 r_d
  have hT_le_ball : (T r_d).card ≤ Set.ncard {x : V | G.dist o x ≤ r_d} := by
    rw [Set.ncard_eq_toFinset_card _ (ball_finite hconn o r_d)]
    exact Finset.card_filter_le _ _
  have hupper : ((T r_d).card : ℝ) ≤ (((r_d + 2 * d + 1).choose (2 * d + 1) : ℕ) : ℝ) := by
    exact_mod_cast le_trans hT_le_ball hrough.2
  linarith

/-- Full piece partition data from Lemma 3.1. -/
structure PiecePartitionData {V : Type} [LinearOrder V] (G : SimpleGraph V)
    [∀ v : V, Fintype (G.neighborSet v)] (o : V) (d r_d : ℕ) where
  N : ℕ
  root : Fin N → V
  rem : Fin N → Set V
  N_le : N ≤ (r_d + 2 * d + 1).choose (2 * d + 1)
  rem_closed : ∀ j : Fin N, IsParentClosed G o (rem j)
  root_mem : ∀ j : Fin N, root j ∈ rem j
  root_dist_lt : ∀ j : Fin N, G.dist o (root j) < r_d
  root_lap_nonpos : ∀ j : Fin N, childCountIn G o (rem j) (root j) ≤ parentCount G o (root j)
  cover : ∀ x : V, ∃! j : Fin N, x ∈ Piece G o (rem j) (root j)
  not_mem_rem_iff : ∀ j : Fin N, ∀ x : V,
    x ∉ rem j ↔ ∃ i : Fin N, i < j ∧ x ∈ Piece G o (rem i) (root i)

/-- **Lemma 3.1 (`arXiv:2612.33406`)**: Construct the partition of `V` into `N ≤ M_d` pieces. -/
theorem exists_piecePartition (d : ℕ) (hd : 2 ≤ d)
    (r_d : ℕ) (hrd1 : 1 ≤ r_d)
    (hrd : (((r_d + 2 * d + 1).choose (2 * d + 1) : ℕ) : ℝ) < (1 + 1 / (d : ℝ)) ^ r_d)
    {V : Type} [LinearOrder V] (G : SimpleGraph V) [∀ v : V, Fintype (G.neighborSet v)]
    (hconn : G.Connected)
    (hdeg : ∀ v : V, Fintype.card (G.neighborSet v) ≤ d)
    (hcurv : HasNonnegLLY G) (o : V) :
    Nonempty (PiecePartitionData G o d r_d) := by
  classical
  -- Build a partial peeling from any parent-closed `F` by strong induction on `|(F ∩ B(o, r_d))|`.
  suffices hbuild : ∀ (m : ℕ) (F : Set V),
      IsParentClosed G o F →
      ((ball_finite hconn o r_d).toFinset.filter (· ∈ F)).card ≤ m →
      ∃ (N : ℕ) (root : Fin N → V) (rem : Fin N → Set V),
        N ≤ m ∧
        (∀ j : Fin N, IsParentClosed G o (rem j) ∧ root j ∈ rem j ∧
          G.dist o (root j) < r_d ∧ childCountIn G o (rem j) (root j) ≤ parentCount G o (root j)) ∧
        (∀ j : Fin N, rem j ⊆ F) ∧
        (∀ x : V, x ∈ F ↔ ∃ j : Fin N, x ∈ Piece G o (rem j) (root j)) ∧
        (∀ j : Fin N, ∀ x ∈ F, x ∉ rem j ↔ ∃ i : Fin N, i < j ∧ x ∈ Piece G o (rem i) (root i)) ∧
        (∀ i j : Fin N, i < j → Disjoint (Piece G o (rem i) (root i)) (Piece G o (rem j) (root j))) by
    have hball_le : ((ball_finite hconn o r_d).toFinset.filter (· ∈ (Set.univ : Set V))).card ≤
        (r_d + 2 * d + 1).choose (2 * d + 1) := by
      have hrough := (lly_rough_sphere_and_ball_bounds_proof d hd G hconn hdeg hcurv o).2 r_d
      rw [Set.ncard_eq_toFinset_card _ (ball_finite hconn o r_d)] at hrough
      exact le_trans (Finset.card_filter_le _ _) hrough.2
    obtain ⟨N, root, rem, hN, hprops, _, hcov, hrem, hdisj⟩ :=
      hbuild ((r_d + 2 * d + 1).choose (2 * d + 1)) Set.univ (fun _ _ _ _ _ => Set.mem_univ _) (by convert hball_le)
    refine ⟨⟨N, root, rem, hN,
      fun j => (hprops j).1,
      fun j => (hprops j).2.1,
      fun j => (hprops j).2.2.1,
      fun j => (hprops j).2.2.2,
      fun x => ?_,
      fun j x => hrem j x (Set.mem_univ x)⟩⟩
    obtain ⟨j, hj⟩ := (hcov x).mp (Set.mem_univ x)
    refine ⟨j, hj, fun j' hj' => ?_⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact Set.disjoint_left.mp (hdisj j' j hlt) hj' hj
    · exact Set.disjoint_left.mp (hdisj j j' hgt) hj hj'
  intro m
  induction m with
  | zero =>
    intro F hF hcard0
    have hF_empty : F = ∅ := by
      by_contra hne
      have hFne : F.Nonempty := Set.nonempty_iff_ne_empty.mpr hne
      have hoF : o ∈ F := parentClosed_mem_root hconn o hF hFne
      have ho_mem : o ∈ (ball_finite hconn o r_d).toFinset.filter (· ∈ F) := by
        simp [hoF]
      have hpos : 0 < ((ball_finite hconn o r_d).toFinset.filter (· ∈ F)).card :=
        Finset.card_pos.mpr ⟨o, ho_mem⟩
      omega
    subst hF_empty
    refine ⟨0, Fin.elim0, Fin.elim0, le_refl 0, fun j => Fin.elim0 j, fun j => Fin.elim0 j,
      fun x => by simp, fun j => Fin.elim0 j, fun i => Fin.elim0 i⟩
  | succ k ih =>
    intro F hF hcard
    by_cases hne : F.Nonempty
    · obtain ⟨v, hvF, hv_dist, hv_lap⟩ :=
        exists_good_root d hd r_d hrd1 hrd hconn hdeg hcurv o hF hne
      set F' : Set V := F \ Piece G o F v
      have hF' : IsParentClosed G o F' := parentClosed_sdiff_piece hF v
      have hcard' : ((ball_finite hconn o r_d).toFinset.filter (· ∈ F')).card ≤ k := by
        have hss : (ball_finite hconn o r_d).toFinset.filter (· ∈ F') ⊂
            (ball_finite hconn o r_d).toFinset.filter (· ∈ F) := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨?_, ?_⟩
          · intro x hx
            simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hx ⊢
            exact ⟨hx.1, hx.2.1⟩
          · intro heq
            have hv_in : v ∈ (ball_finite hconn o r_d).toFinset.filter (· ∈ F) := by
              simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
              exact ⟨by omega, hvF⟩
            rw [← heq] at hv_in
            exact (Finset.mem_filter.mp hv_in).2.2 (root_mem_piece hvF)
        have hlt := Finset.card_lt_card hss
        omega
      obtain ⟨N', root', rem', hN', hprops', hsub', hcov', hrem', hdisj'⟩ := ih F' hF' (by convert hcard')
      let root : Fin (N' + 1) → V := Fin.cons v root'
      let rem : Fin (N' + 1) → Set V := Fin.cons F rem'
      refine ⟨N' + 1, root, rem, by omega, ?_, ?_, ?_, ?_, ?_⟩
      · intro j
        refine j.cases ?_ (fun i => ?_)
        · exact ⟨hF, hvF, hv_dist, hv_lap⟩
        · exact hprops' i
      · intro j
        refine j.cases (Set.Subset.refl F) (fun i => Set.Subset.trans (hsub' i) Set.sdiff_subset)
      · intro x
        constructor
        · intro hxF
          by_cases hxQ : x ∈ Piece G o F v
          · exact ⟨0, hxQ⟩
          · obtain ⟨i, hi⟩ := (hcov' x).mp ⟨hxF, hxQ⟩
            exact ⟨i.succ, hi⟩
        · rintro ⟨j, hj⟩
          refine j.cases ?_ (fun i hi => ?_) hj
          · intro h0; exact piece_subset h0
          · exact Set.sdiff_subset ((hcov' x).mpr ⟨i, hi⟩)
      · intro j x hxF
        refine j.cases ?_ (fun i => ?_)
        · simp only [rem, Fin.cons_zero]
          constructor
          · intro hnot; exact (hnot hxF).elim
          · rintro ⟨i, hi, _⟩; exact (Fin.not_lt_zero i hi).elim
        · simp only [rem, Fin.cons_succ]
          by_cases hxQ : x ∈ Piece G o F v
          · constructor
            · intro _; exact ⟨0, Fin.succ_pos i, hxQ⟩
            · intro _ hmem
              have hxF' : x ∈ F' := hsub' i hmem
              exact hxF'.2 hxQ
          · have hxF' : x ∈ F' := ⟨hxF, hxQ⟩
            rw [hrem' i x hxF']
            constructor
            · rintro ⟨i', hi', hmem⟩
              exact ⟨i'.succ, Fin.succ_lt_succ_iff.mpr hi', hmem⟩
            · rintro ⟨j', hj', hmem⟩
              refine j'.cases ?_ (fun i' hi' hmem' => ?_) hj' hmem
              · intro _ hq; exact (hxQ hq).elim
              · exact ⟨i', Fin.succ_lt_succ_iff.mp hi', hmem'⟩
      · intro i j hij
        refine i.cases ?_ (fun i' => ?_) hij
        · refine j.cases (fun h => (lt_irrefl _ h).elim) (fun j' _ => ?_)
          rw [Set.disjoint_left]
          intro x hxQ hxQ'
          have hxF' : x ∈ F' := hsub' j' (piece_subset hxQ')
          exact hxF'.2 hxQ
        · refine j.cases (fun h => (Fin.not_lt_zero _ h).elim) (fun j' h => ?_)
          exact hdisj' i' j' (Fin.succ_lt_succ_iff.mp h)
    · have hF_empty : F = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
      subst hF_empty
      refine ⟨0, Fin.elim0, Fin.elim0, Nat.zero_le _, fun j => Fin.elim0 j, fun j => Fin.elim0 j,
        fun x => by simp, fun j => Fin.elim0 j, fun i => Fin.elim0 i⟩

/-! ### Global order and unified per-vertex quantities from `PiecePartitionData` -/

section PartitionCounts

variable {V : Type} [LinearOrder V] {G : SimpleGraph V} [∀ v : V, Fintype (G.neighborSet v)]
variable {o : V} {d r_d : ℕ} (P : PiecePartitionData G o d r_d)

/-- Unique piece index `j(x)` containing `x`. -/
@[expose] def pIdx (x : V) : Fin P.N :=
  Classical.choose (P.cover x).exists

lemma mem_piece_pIdx (x : V) : x ∈ Piece G o (P.rem (pIdx P x)) (P.root (pIdx P x)) :=
  Classical.choose_spec (P.cover x).exists

lemma pIdx_eq_of_mem {x : V} {j : Fin P.N} (hx : x ∈ Piece G o (P.rem j) (P.root j)) :
    pIdx P x = j :=
  (P.cover x).unique (mem_piece_pIdx P x) hx

/-- Per-vertex tree child count `c_x` in `x`'s own piece. -/
@[expose] def pChild (x : V) : ℕ :=
  treeChildCount G o (P.rem (pIdx P x)) (P.root (pIdx P x)) x

/-- Per-vertex earlier horizontal count `b_x` in `x`'s own piece. -/
@[expose] def pHoriz (x : V) : ℕ :=
  earlierHorizCount G o (P.rem (pIdx P x)) (P.root (pIdx P x)) x

/-- Per-vertex rank sum `q_x` in `x`'s own piece. -/
@[expose] def pRankSum (x : V) : ℕ :=
  rankSum G o (P.rem (pIdx P x)) (P.root (pIdx P x)) x

/-- Global strict order on vertices: first by piece index, then by `lexDiffLT` of `firstPath`. -/
@[expose] def globalLT (x y : V) : Prop :=
  pIdx P x < pIdx P y ∨
  (pIdx P x = pIdx P y ∧
    lexDiffLT (firstPath G o (P.rem (pIdx P x)) (P.root (pIdx P x)) x)
      (firstPath G o (P.rem (pIdx P y)) (P.root (pIdx P y)) y))

lemma globalLT_asymm {x y : V} (h : globalLT P x y) : ¬ globalLT P y x := by
  intro h'
  rcases h with h1 | ⟨heq, h1⟩ <;> rcases h' with h2 | ⟨heq', h2⟩
  · exact lt_asymm h1 h2
  · exact lt_irrefl _ (heq' ▸ h1)
  · exact lt_irrefl _ (heq ▸ h2)
  · exact lexDiffLT_irrefl _ (lexDiffLT_trans h1 h2)

lemma globalLT_trichotomy_same_dist {x y : V} (hdist : G.dist o x = G.dist o y) (hne : x ≠ y) :
    globalLT P x y ∨ globalLT P y x := by
  rcases lt_trichotomy (pIdx P x) (pIdx P y) with hlt | heq | hgt
  · exact Or.inl (Or.inl hlt)
  · have hlen :
        (firstPath G o (P.rem (pIdx P x)) (P.root (pIdx P x)) x).length =
        (firstPath G o (P.rem (pIdx P y)) (P.root (pIdx P y)) y).length := by
      rw [firstPath_length (mem_piece_pIdx P x), firstPath_length (mem_piece_pIdx P y), heq, hdist]
    have hneq_path :
        firstPath G o (P.rem (pIdx P x)) (P.root (pIdx P x)) x ≠
        firstPath G o (P.rem (pIdx P y)) (P.root (pIdx P y)) y := by
      intro hpeq
      have hl1 := (firstPath_spec (G := G) (o := o) (F := P.rem (pIdx P x)) (mem_piece_pIdx P x)).2.1
      have hl2 := (firstPath_spec (G := G) (o := o) (F := P.rem (pIdx P y)) (mem_piece_pIdx P y)).2.1
      rw [hpeq] at hl1
      exact hne (Option.some.inj (hl1.symm.trans hl2))
    rcases lexDiffLT_trichotomy_of_length_eq hlen with h1 | h2 | h3
    · exact Or.inl (Or.inr ⟨heq, h1⟩)
    · exact (hneq_path h2).elim
    · exact Or.inr (Or.inr ⟨heq.symm, h3⟩)
  · exact Or.inr (Or.inl hgt)

/-- `pHoriz P x` counts horizontal neighbors `z` of `x` with `globalLT P z x`. -/
lemma pHoriz_eq_globalLT (x : V) :
    pHoriz P x =
    open Classical in (Finset.univ.filter (fun z : G.neighborSet x =>
      G.dist o z.1 = G.dist o x ∧ globalLT P z.1 x)).card := by
  unfold pHoriz earlierHorizCount
  classical
  congr 1; ext z
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  apply and_congr_right
  intro _
  rw [P.not_mem_rem_iff (pIdx P x) z.1]
  unfold globalLT
  constructor
  · rintro (⟨i, hi, hzQi⟩ | ⟨hzQ, hlt⟩)
    · exact Or.inl (by rwa [pIdx_eq_of_mem P hzQi])
    · have hidx := pIdx_eq_of_mem P hzQ
      refine Or.inr ⟨hidx, ?_⟩
      simpa [hidx] using hlt
  · rintro (hlt | ⟨hidx, hlt⟩)
    · exact Or.inl ⟨pIdx P z.1, hlt, mem_piece_pIdx P z.1⟩
    · refine Or.inr ⟨?_, ?_⟩
      · have := mem_piece_pIdx P z.1; rwa [hidx] at this
      · simpa [hidx] using hlt

/-- **Equation (3.2) (`arXiv:2612.33406`)**: For every `x : V`,
`c_x + q_x * D_x / d ≤ a_x + b_x`. -/
lemma main_vertex_ineq (hconn : G.Connected) (hd : 1 ≤ d)
    (hdeg : ∀ v : V, Fintype.card (G.neighborSet v) ≤ d) (hcurv : HasNonnegLLY G)
    (hpos : ∀ v : V, 0 < Fintype.card (G.neighborSet v)) (x : V) :
    (pChild P x : ℝ) + (pRankSum P x : ℝ) * (Fintype.card (G.neighborSet x) : ℝ) / (d : ℝ) ≤
    (parentCount G o x : ℝ) + (pHoriz P x : ℝ) := by
  set j := pIdx P x
  have hrank := (rank_inequality hconn d hd hdeg hcurv (P.rem_closed j) (P.root_mem j) hpos x
    (mem_piece_pIdx P x)).2
  have hLv : graphLaplacian G (loweredDist G o (P.rem j)) (P.root j) ≤ 0 := by
    rw [graphLaplacian_loweredDist hconn o (P.rem_closed j) (P.root_mem j)]
    apply div_nonpos_of_nonpos_of_nonneg _ (Nat.cast_nonneg _)
    have hlap : (childCountIn G o (P.rem j) (P.root j) : ℝ) ≤ (parentCount G o (P.root j) : ℝ) := by
      exact_mod_cast P.root_lap_nonpos j
    have hhor : (0 : ℝ) ≤ (horizCountOut G o (P.rem j) (P.root j) : ℝ) := Nat.cast_nonneg _
    linarith
  have hsig : sigmaFn G o (P.rem j) (P.root j) x ≤ -((pRankSum P x : ℝ) / (d : ℝ)) := by
    change sigmaFn G o (P.rem j) (P.root j) x ≤ -((rankSum G o (P.rem j) (P.root j) x : ℝ) / (d : ℝ))
    linarith
  unfold sigmaFn at hsig
  have hDx_pos : (0 : ℝ) < (Fintype.card (G.neighborSet x) : ℝ) := by exact_mod_cast hpos x
  rw [div_le_iff₀ hDx_pos] at hsig
  change ((pChild P x : ℝ) - (parentCount G o x : ℝ) - (pHoriz P x : ℝ)) ≤
    -((pRankSum P x : ℝ) / (d : ℝ)) * (Fintype.card (G.neighborSet x) : ℝ) at hsig
  have hrhs : -((pRankSum P x : ℝ) / (d : ℝ)) * (Fintype.card (G.neighborSet x) : ℝ) =
      -((pRankSum P x : ℝ) * (Fintype.card (G.neighborSet x) : ℝ) / (d : ℝ)) := by ring
  linarith

/-- Sum of `2 * b_x` over any finite set `T` equals the number of ordered horizontal adjacent pairs in `T × T`
when `T` contains all horizontal neighbors of its vertices (e.g. a sphere `S(o, t)` or a ball `B(o, r)`). -/
lemma two_mul_sum_pHoriz {T : Finset V}
    (hclosed : ∀ x ∈ T, ∀ y : V, G.Adj x y → G.dist o y = G.dist o x → y ∈ T) :
    2 * (∑ x ∈ T, pHoriz P x) =
    open Classical in ∑ x ∈ T, ∑ y ∈ T, if G.Adj x y ∧ G.dist o y = G.dist o x then 1 else 0 := by
  classical
  have h1 : (∑ x ∈ T, pHoriz P x) =
      ∑ x ∈ T, ∑ y ∈ T, if G.Adj x y ∧ G.dist o y = G.dist o x ∧ globalLT P y x then 1 else 0 := by
    apply Finset.sum_congr rfl
    intro x hx
    rw [pHoriz_eq_globalLT P x]
    have hbij :
        (Finset.univ.filter (fun z : G.neighborSet x => G.dist o z.1 = G.dist o x ∧ globalLT P z.1 x)).card =
        (T.filter (fun y => G.Adj x y ∧ G.dist o y = G.dist o x ∧ globalLT P y x)).card := by
      refine Finset.card_bij (fun z _ => z.1)
        (fun z hz => by
          have hz' := (Finset.mem_filter.mp hz).2
          exact Finset.mem_filter.mpr ⟨hclosed x hx z.1 z.2 hz'.1, z.2, hz'.1, hz'.2⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun y hy => by
          have hy' := (Finset.mem_filter.mp hy).2
          exact ⟨⟨y, hy'.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy'.2.1, hy'.2.2⟩, rfl⟩)
    rw [hbij, Finset.card_filter]
  have h2 : (∑ x ∈ T, ∑ y ∈ T, if G.Adj x y ∧ G.dist o y = G.dist o x ∧ globalLT P y x then 1 else 0) =
      ∑ x ∈ T, ∑ y ∈ T, if G.Adj x y ∧ G.dist o y = G.dist o x ∧ globalLT P x y then 1 else 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro x _
    apply Finset.sum_congr rfl; intro y _
    simp only [G.adj_comm, eq_comm]
  have hsum :
      (∑ x ∈ T, ∑ y ∈ T, if G.Adj x y ∧ G.dist o y = G.dist o x ∧ globalLT P y x then 1 else 0) +
      (∑ x ∈ T, ∑ y ∈ T, if G.Adj x y ∧ G.dist o y = G.dist o x ∧ globalLT P x y then 1 else 0) =
      ∑ x ∈ T, ∑ y ∈ T, if G.Adj x y ∧ G.dist o y = G.dist o x then 1 else 0 := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro x _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro y _
    by_cases hadj : G.Adj x y ∧ G.dist o y = G.dist o x
    · have hne : x ≠ y := G.ne_of_adj hadj.1
      rcases globalLT_trichotomy_same_dist P hadj.2.symm hne with hxy | hyx
      · have hnot := globalLT_asymm P hxy
        simp [hadj.1, hadj.2, hxy, hnot]
      · have hnot := globalLT_asymm P hyx
        simp [hadj.1, hadj.2, hyx, hnot]
    · have hn1 : ¬ (G.Adj x y ∧ G.dist o y = G.dist o x ∧ globalLT P y x) :=
        fun h => hadj ⟨h.1, h.2.1⟩
      have hn2 : ¬ (G.Adj x y ∧ G.dist o y = G.dist o x ∧ globalLT P x y) :=
        fun h => hadj ⟨h.1, h.2.1⟩
      simp [hadj, hn1, hn2]
  omega

/-- Counting low-rank vertices (`q_x < k`) on sphere `S(o, t)`. -/
lemma card_sphere_lowRank_le (hconn : G.Connected) (t k : ℕ) (hk : 1 ≤ k) :
    Set.ncard {x : V | G.dist o x = t ∧ pRankSum P x < k} ≤
    P.N * (t + k - 1).choose (k - 1) := by
  have hsub : {x : V | G.dist o x = t ∧ pRankSum P x < k} ⊆
      ⋃ j : Fin P.N, {x : V | x ∈ Piece G o (P.rem j) (P.root j) ∧
        G.dist o x = t ∧ rankSum G o (P.rem j) (P.root j) x ≤ k - 1} := by
    intro x hx
    rw [Set.mem_ofPred_eq] at hx
    refine Set.mem_iUnion.mpr ⟨pIdx P x, mem_piece_pIdx P x, hx.1, ?_⟩
    have := hx.2
    unfold pRankSum at this
    omega
  have hfin_j : ∀ j : Fin P.N, Set.Finite
      {x : V | x ∈ Piece G o (P.rem j) (P.root j) ∧
        G.dist o x = t ∧ rankSum G o (P.rem j) (P.root j) x ≤ k - 1} :=
    fun j => (sphere_finite hconn o t).subset (fun _ h => h.2.1)
  have hfin_u : (⋃ j : Fin P.N, {x : V | x ∈ Piece G o (P.rem j) (P.root j) ∧
      G.dist o x = t ∧ rankSum G o (P.rem j) (P.root j) x ≤ k - 1}).Finite :=
    Set.finite_iUnion hfin_j
  have hcard_j : ∀ j : Fin P.N,
      Set.ncard {x : V | x ∈ Piece G o (P.rem j) (P.root j) ∧
        G.dist o x = t ∧ rankSum G o (P.rem j) (P.root j) x ≤ k - 1} ≤
      (t + k - 1).choose (k - 1) := by
    intro j
    by_cases hle : G.dist o (P.root j) ≤ t
    · set n := t - G.dist o (P.root j)
      have htn : t = G.dist o (P.root j) + n := by omega
      have hEq : {x : V | x ∈ Piece G o (P.rem j) (P.root j) ∧
          G.dist o x = t ∧ rankSum G o (P.rem j) (P.root j) x ≤ k - 1} =
          {x : V | x ∈ Piece G o (P.rem j) (P.root j) ∧
          G.dist o x = G.dist o (P.root j) + n ∧ rankSum G o (P.rem j) (P.root j) x ≤ k - 1} := by
        rw [← htn]
      rw [hEq]
      calc Set.ncard _ ≤ (n + (k - 1)).choose (k - 1) :=
            card_piece_rank_le hconn (P.root_mem j) n (k - 1)
        _ ≤ (t + k - 1).choose (k - 1) := Nat.choose_le_choose (k - 1) (by omega)
    · have hempty : {x : V | x ∈ Piece G o (P.rem j) (P.root j) ∧
          G.dist o x = t ∧ rankSum G o (P.rem j) (P.root j) x ≤ k - 1} = ∅ := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨hxQ, hdist, _⟩
        have hspec := firstPath_spec (G := G) (o := o) (F := P.rem j) hxQ
        have := isUpPath_last_dist hspec.1 hspec.2.1
        omega
      rw [hempty, Set.ncard_empty]
      exact Nat.zero_le _
  have hle_sum : Set.ncard (⋃ j : Fin P.N, {x : V | x ∈ Piece G o (P.rem j) (P.root j) ∧
      G.dist o x = t ∧ rankSum G o (P.rem j) (P.root j) x ≤ k - 1}) ≤
      ∑ j : Fin P.N, Set.ncard {x : V | x ∈ Piece G o (P.rem j) (P.root j) ∧
        G.dist o x = t ∧ rankSum G o (P.rem j) (P.root j) x ≤ k - 1} := by
    have hEq_u : (⋃ j : Fin P.N, {x : V | x ∈ Piece G o (P.rem j) (P.root j) ∧
        G.dist o x = t ∧ rankSum G o (P.rem j) (P.root j) x ≤ k - 1}) =
        ⋃ j ∈ (Finset.univ : Finset (Fin P.N)), {x : V | x ∈ Piece G o (P.rem j) (P.root j) ∧
        G.dist o x = t ∧ rankSum G o (P.rem j) (P.root j) x ≤ k - 1} := by simp
    rw [hEq_u]
    classical
    have hbi := Finset.card_biUnion_le (s := (Finset.univ : Finset (Fin P.N)))
      (t := fun j => (hfin_j j).toFinset)
    have hto : (hfin_u.toFinset) =
        (Finset.univ : Finset (Fin P.N)).biUnion (fun j => (hfin_j j).toFinset) := by
      ext x
      simp only [Set.Finite.mem_toFinset, Set.mem_iUnion, Finset.mem_biUnion, Finset.mem_univ, true_and]
    rw [← hEq_u, Set.ncard_eq_toFinset_card _ hfin_u, hto]
    refine le_trans hbi (Finset.sum_le_sum fun j _ => ?_)
    rw [Set.ncard_eq_toFinset_card _ (hfin_j j)]
  calc Set.ncard {x : V | G.dist o x = t ∧ pRankSum P x < k}
      ≤ Set.ncard _ := Set.ncard_le_ncard hsub hfin_u
    _ ≤ ∑ j : Fin P.N, Set.ncard _ := hle_sum
    _ ≤ ∑ _j : Fin P.N, (t + k - 1).choose (k - 1) := Finset.sum_le_sum (fun j _ => hcard_j j)
    _ = P.N * (t + k - 1).choose (k - 1) := by simp

end PartitionCounts

/-! ### Appendix A: Direct explicit ball volume bound -/

/-- **Appendix A (`arXiv:2612.33406`)**: `|B(o, r)| ≤ 2 M_d (1 + k C(r + k, k))`. -/
theorem lly_explicit_direct_ball_bound_proof (d : ℕ) (hd : 2 ≤ d)
    (r_d : ℕ) (hrd1 : 1 ≤ r_d)
    (hrd : (((r_d + 2 * d + 1).choose (2 * d + 1) : ℕ) : ℝ) < (1 + 1 / (d : ℝ)) ^ r_d)
    {V : Type} (G : SimpleGraph V) [∀ v : V, Fintype (G.neighborSet v)]
    (hconn : G.Connected)
    (hdeg : ∀ v : V, Fintype.card (G.neighborSet v) ≤ d)
    (hcurv : HasNonnegLLY G) (o : V) (r : ℕ) (_hr : 1 ≤ r) :
    Set.Finite {x : V | G.dist o x ≤ r} ∧
    Set.ncard {x : V | G.dist o x ≤ r} ≤
      2 * (r_d + 2 * d + 1).choose (2 * d + 1) * (1 + (d / 2) * (r + d / 2).choose (d / 2)) := by
  refine ⟨ball_finite hconn o r, ?_⟩
  set M_d : ℕ := (r_d + 2 * d + 1).choose (2 * d + 1)
  set k : ℕ := d / 2
  have hk1 : 1 ≤ k := by omega
  have hMd_pos : 1 ≤ M_d := Nat.choose_pos (by omega)
  by_cases htriv : ∀ x : V, x = o
  · have heq : {x : V | G.dist o x ≤ r} = {o} := by
      ext x; simp [htriv x]
    rw [heq, Set.ncard_singleton]
    have : 2 * M_d * (1 + k * (r + k).choose k) ≥ 2 * 1 * 1 := by
      apply Nat.mul_le_mul (Nat.mul_le_mul_left 2 hMd_pos) (by omega)
    omega
  · push Not at htriv
    obtain ⟨w₀, hw₀⟩ := htriv
    have hpos : ∀ u : V, 0 < Fintype.card (G.neighborSet u) := by
      intro u
      have hne_u : ∃ w : V, w ≠ u := by
        by_cases hu : u = o
        · exact ⟨w₀, by rwa [hu]⟩
        · exact ⟨o, Ne.symm hu⟩
      obtain ⟨w, hwu⟩ := hne_u
      obtain ⟨p, _⟩ := (hconn u w).exists_walk_length_eq_dist
      cases p with
      | nil => exact (hwu rfl).elim
      | @cons _ z _ huz _ => exact card_neighborSet_pos_of_adj huz
    let _ : LinearOrder V := arbLinearOrder V
    obtain ⟨P⟩ := exists_piecePartition d hd r_d hrd1 hrd G hconn hdeg hcurv o
    classical
    set T : Finset V := (ball_finite hconn o r).toFinset
    have hT_card : Set.ncard {x : V | G.dist o x ≤ r} = T.card :=
      Set.ncard_eq_toFinset_card _ (ball_finite hconn o r)
    rw [hT_card]
    set U : ℕ := (T.filter (fun x => pRankSum P x < k)).card
    set V_T : ℕ := ∑ x ∈ T, Fintype.card (G.neighborSet x)
    -- Bound `U ≤ M_d * C(r + k, k)` by summing sphere low-rank bounds over `t = 0..r`.
    have hU_le : U ≤ M_d * (r + k).choose k := by
      have hball_u : ∀ m : ℕ,
          Set.ncard {x : V | G.dist o x ≤ m ∧ pRankSum P x < k} ≤
          P.N * (m + k).choose k := by
        intro m
        induction m with
        | zero =>
          have heq : {x : V | G.dist o x ≤ 0 ∧ pRankSum P x < k} =
              {x : V | G.dist o x = 0 ∧ pRankSum P x < k} := by
            ext x; simp
          rw [heq]
          have h0 := card_sphere_lowRank_le P hconn 0 k hk1
          have hc0 : (0 + k - 1).choose (k - 1) = (0 + k).choose k := by
            have h1 : 0 + k - 1 = k - 1 := by omega
            rw [h1, zero_add, Nat.choose_self, Nat.choose_self]
          rwa [hc0] at h0
        | succ s ih =>
          have hun : {x : V | G.dist o x ≤ s + 1 ∧ pRankSum P x < k} =
              {x : V | G.dist o x ≤ s ∧ pRankSum P x < k} ∪
              {x : V | G.dist o x = s + 1 ∧ pRankSum P x < k} := by
            ext x; simp only [Set.mem_ofPred_eq, Set.mem_union]; omega
          rw [hun]
          have h1 := Set.ncard_union_le {x : V | G.dist o x ≤ s ∧ pRankSum P x < k}
            {x : V | G.dist o x = s + 1 ∧ pRankSum P x < k}
          have h2 := card_sphere_lowRank_le P hconn (s + 1) k hk1
          have hch : (s + k).choose k + (s + 1 + k - 1).choose (k - 1) = (s + 1 + k).choose k := by
            obtain ⟨k', hk'⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
            rw [hk']
            have hA : s + 1 + (k' + 1) - 1 = s + (k' + 1) := by omega
            have hB : s + 1 + (k' + 1) = (s + (k' + 1)) + 1 := by omega
            rw [hA, hB, Nat.add_sub_cancel, add_comm]
            exact (Nat.choose_succ_succ (s + (k' + 1)) k').symm
          calc Set.ncard _ ≤ P.N * (s + k).choose k + P.N * (s + 1 + k - 1).choose (k - 1) := by omega
            _ = P.N * ((s + k).choose k + (s + 1 + k - 1).choose (k - 1)) := by ring
            _ = P.N * (s + 1 + k).choose k := by rw [hch]
      have hU_eq : U = Set.ncard {x : V | G.dist o x ≤ r ∧ pRankSum P x < k} := by
        have hfin : Set.Finite {x : V | G.dist o x ≤ r ∧ pRankSum P x < k} :=
          (ball_finite hconn o r).subset (fun _ h => h.1)
        rw [Set.ncard_eq_toFinset_card _ hfin]
        change ({x ∈ T | pRankSum P x < k}).card = hfin.toFinset.card
        congr 1; ext x
        simp [T]
      rw [hU_eq]
      exact le_trans (hball_u r) (Nat.mul_le_mul_right _ P.N_le)
    -- Lower bound `∑ x ∈ T, pChild P x ≥ T.card - P.N ≥ T.card - M_d`.
    have hchild_ge : T.card ≤ (∑ x ∈ T, pChild P x) + M_d := by
      set Roots : Finset V := Finset.univ.image P.root
      have hRoots_le : Roots.card ≤ M_d := le_trans Finset.card_image_le (by simpa using P.N_le)
      -- Every `y ∈ T \ Roots` has a unique tree parent `x ∈ T` in its piece.
      have hmap : (T \ Roots).card ≤ ∑ x ∈ T, pChild P x := by
        have hsum_eq : (∑ x ∈ T, pChild P x) =
            ∑ x ∈ T, (Finset.univ.filter (fun z : G.neighborSet x =>
              IsTreeChild G o (P.rem (pIdx P x)) (P.root (pIdx P x)) x z.1)).card := rfl
        -- Count via `T \ Roots` mapped into `∑ x ∈ T, (treeChildren x)`.
        have hcard_le : (T \ Roots).card ≤
            ((T.sigma (fun x => Finset.univ.filter (fun z : G.neighborSet x =>
              IsTreeChild G o (P.rem (pIdx P x)) (P.root (pIdx P x)) x z.1))).card) := by
          have hex_par : ∀ y ∈ T \ Roots, ∃ x ∈ T, ∃ hxy : G.Adj x y,
              IsTreeChild G o (P.rem (pIdx P x)) (P.root (pIdx P x)) x y := by
            intro y hy
            have hyT : y ∈ T := (Finset.mem_sdiff.mp hy).1
            have hyNotR : y ∉ Roots := (Finset.mem_sdiff.mp hy).2
            have hy_ne : y ≠ P.root (pIdx P y) := by
              intro heq; apply hyNotR; exact Finset.mem_image.mpr ⟨pIdx P y, Finset.mem_univ _, heq.symm⟩
            obtain ⟨x, htc, _⟩ := exists_unique_treeParent (mem_piece_pIdx P y) hy_ne
            obtain ⟨hxy, hdist, _⟩ := isTreeChild_adj_dist htc
            have hx_idx : pIdx P x = pIdx P y := pIdx_eq_of_mem P htc.1
            have hxT : x ∈ T := by
              simp only [T, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hyT ⊢
              omega
            refine ⟨x, hxT, hxy, ?_⟩
            simpa [hx_idx] using htc
          refine Finset.card_le_card_of_injOn
            (fun y =>
              if hy : y ∈ T \ Roots then
                let x := Classical.choose (hex_par y hy)
                let hxy := Classical.choose (Classical.choose_spec (hex_par y hy)).2
                ⟨x, ⟨y, hxy⟩⟩
              else ⟨o, Classical.choice (Fintype.card_pos_iff.mp (hpos o))⟩)
            ?_ ?_
          · intro y hy
            rw [Finset.mem_coe] at hy ⊢
            simp only [hy, ↓reduceDIte, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and]
            have hx := Classical.choose_spec (hex_par y hy)
            have hxy := Classical.choose_spec hx.2
            exact ⟨hx.1, hxy⟩
          · intro y₁ hy₁ y₂ hy₂ heq
            rw [Finset.mem_coe] at hy₁ hy₂
            simp only [hy₁, hy₂, ↓reduceDIte] at heq
            have h2 := congrArg (fun p : (x : V) × G.neighborSet x => p.2.1) heq
            exact h2
        rw [Finset.card_sigma] at hcard_le
        exact hcard_le
      have hsdiff : T.card ≤ (T \ Roots).card + Roots.card := by
        have := Finset.card_sdiff_add_card_inter T Roots
        have hle := Finset.card_le_card (Finset.inter_subset_right (s₁ := T) (s₂ := Roots))
        omega
      omega
    -- Upper bound `2 * ∑ x ∈ T, (a_x + b_x) ≤ V_T`.
    have hab_le : 2 * (∑ x ∈ T, (parentCount G o x + pHoriz P x)) ≤ V_T := by
      have hhor_eq := two_mul_sum_pHoriz P (T := T) (fun x hx y hxy hdist => by
        simp only [T, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hx ⊢; omega)
      have hpar_eq : 2 * (∑ x ∈ T, parentCount G o x) =
          ∑ x ∈ T, ∑ y ∈ T, if G.Adj x y ∧ G.dist o y ≠ G.dist o x then 1 else 0 := by
        have h1 : (∑ x ∈ T, parentCount G o x) =
            ∑ x ∈ T, ∑ y ∈ T, if G.Adj x y ∧ G.dist o y + 1 = G.dist o x then 1 else 0 := by
          apply Finset.sum_congr rfl; intro x hx
          have hx_dist : G.dist o x ≤ r := by rw [Set.Finite.mem_toFinset] at hx; exact hx
          unfold parentCount
          have hbij : (Finset.univ.filter (fun z : G.neighborSet x => G.dist o z.1 + 1 = G.dist o x)).card =
              (T.filter (fun y => G.Adj x y ∧ G.dist o y + 1 = G.dist o x)).card := by
            refine Finset.card_bij (fun z _ => z.1)
              (fun z hz => by
                have hz' := (Finset.mem_filter.mp hz).2
                refine Finset.mem_filter.mpr ⟨?_, z.2, hz'⟩
                simp only [T, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]; omega)
              (fun _ _ _ _ h => Subtype.ext h)
              (fun y hy => by
                have hy' := (Finset.mem_filter.mp hy).2
                exact ⟨⟨y, hy'.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy'.2⟩, rfl⟩)
          rw [hbij, Finset.card_filter]
        have h2 : (∑ x ∈ T, ∑ y ∈ T, if G.Adj x y ∧ G.dist o y + 1 = G.dist o x then 1 else 0) =
            ∑ x ∈ T, ∑ y ∈ T, if G.Adj x y ∧ G.dist o x + 1 = G.dist o y then 1 else 0 := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro x _
          apply Finset.sum_congr rfl; intro y _
          simp only [G.adj_comm]
        have hsum :
            (∑ x ∈ T, ∑ y ∈ T, if G.Adj x y ∧ G.dist o y + 1 = G.dist o x then 1 else 0) +
            (∑ x ∈ T, ∑ y ∈ T, if G.Adj x y ∧ G.dist o x + 1 = G.dist o y then 1 else 0) =
            ∑ x ∈ T, ∑ y ∈ T, if G.Adj x y ∧ G.dist o y ≠ G.dist o x then 1 else 0 := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro x _
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro y _
          by_cases hadj : G.Adj x y
          · have hdiff := dist_adj_diff_le_one hconn o hadj
            by_cases hne : G.dist o y ≠ G.dist o x
            · rcases (show G.dist o y + 1 = G.dist o x ∨ G.dist o x + 1 = G.dist o y by omega) with h | h
              · have hn : ¬ (G.dist o x + 1 = G.dist o y) := by omega
                simp [hadj, h, hn, hne]
              · have hn : ¬ (G.dist o y + 1 = G.dist o x) := by omega
                simp [hadj, h, hn, hne]
            · push Not at hne
              simp [hadj, hne]
          · simp [hadj]
        omega
      have htot :
          (∑ x ∈ T, ∑ y ∈ T, if G.Adj x y ∧ G.dist o y ≠ G.dist o x then 1 else 0) +
          (∑ x ∈ T, ∑ y ∈ T, if G.Adj x y ∧ G.dist o y = G.dist o x then 1 else 0) =
          ∑ x ∈ T, ∑ y ∈ T, if G.Adj x y then 1 else 0 := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro x _
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro y _
        by_cases hadj : G.Adj x y <;> by_cases heq : G.dist o y = G.dist o x <;> simp [hadj, heq]
      have hdeg_le : (∑ x ∈ T, ∑ y ∈ T, if G.Adj x y then 1 else 0) ≤ V_T := by
        apply Finset.sum_le_sum; intro x _
        have h1 : (∑ y ∈ T, if G.Adj x y then 1 else 0) = (T.filter (fun y => G.Adj x y)).card := by
          rw [Finset.card_filter]
        rw [h1]
        refine Finset.card_le_card_of_injOn (fun y => if h : G.Adj x y then ⟨y, h⟩ else Classical.choice (Fintype.card_pos_iff.mp (hpos x)))
          (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) ?_
        intro y₁ hy₁ y₂ hy₂ heq
        have h1' := (Finset.mem_filter.mp (Finset.mem_coe.mp hy₁)).2
        have h2' := (Finset.mem_filter.mp (Finset.mem_coe.mp hy₂)).2
        simp only [h1', h2', ↓reduceDIte] at heq
        exact congrArg Subtype.val heq
      rw [Finset.sum_add_distrib, mul_add]
      omega
    -- Sum Eq. (3.2) over `T` and combine!
    have hsum_ineq :
        (∑ x ∈ T, (pChild P x : ℝ)) +
        ((k : ℝ) / (d : ℝ)) * (V_T : ℝ) - (k : ℝ) * (U : ℝ) ≤
        (∑ x ∈ T, ((parentCount G o x : ℝ) + (pHoriz P x : ℝ))) := by
      have hsum_main := Finset.sum_le_sum (s := T) (fun x _ =>
        main_vertex_ineq P hconn (by omega) hdeg hcurv hpos x)
      rw [Finset.sum_add_distrib] at hsum_main
      have hrank_lb :
          ((k : ℝ) / (d : ℝ)) * (V_T : ℝ) - (k : ℝ) * (U : ℝ) ≤
          ∑ x ∈ T, (pRankSum P x : ℝ) * (Fintype.card (G.neighborSet x) : ℝ) / (d : ℝ) := by
        have hpt : ∀ x ∈ T,
            ((k : ℝ) / (d : ℝ)) * (Fintype.card (G.neighborSet x) : ℝ) -
            (if pRankSum P x < k then (k : ℝ) else 0) ≤
            (pRankSum P x : ℝ) * (Fintype.card (G.neighborSet x) : ℝ) / (d : ℝ) := by
          intro x _
          by_cases hlt : pRankSum P x < k
          · simp only [hlt, ↓reduceIte]
            have hDx_le : (Fintype.card (G.neighborSet x) : ℝ) ≤ (d : ℝ) := by exact_mod_cast hdeg x
            have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
            have h1 : ((k : ℝ) / (d : ℝ)) * (Fintype.card (G.neighborSet x) : ℝ) ≤ (k : ℝ) := by
              rw [div_mul_eq_mul_div, div_le_iff₀ hd_pos]
              nlinarith [Nat.cast_nonneg (α := ℝ) k]
            have h2 : (0 : ℝ) ≤ (pRankSum P x : ℝ) * (Fintype.card (G.neighborSet x) : ℝ) / (d : ℝ) := by positivity
            linarith
          · simp only [hlt, ↓reduceIte, sub_zero]
            have hk_le : (k : ℝ) ≤ (pRankSum P x : ℝ) := by exact_mod_cast (not_lt.mp hlt)
            rw [div_mul_eq_mul_div]
            exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hk_le (Nat.cast_nonneg _)) (by positivity)
        have hsum_pt := Finset.sum_le_sum hpt
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum_pt
        have hVT_eq : (∑ x ∈ T, (Fintype.card (G.neighborSet x) : ℝ)) = (V_T : ℝ) := by
          simp [V_T]
        have hU_eq : (∑ x ∈ T, if pRankSum P x < k then (k : ℝ) else 0) = (k : ℝ) * (U : ℝ) := by
          rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul, mul_comm]
        rw [hVT_eq, hU_eq] at hsum_pt
        exact hsum_pt
      linarith
    -- Use `(1/2 - k/d) * V_T ≤ T.card / 2`!
    have hVT_le : (V_T : ℝ) ≤ (d : ℝ) * (T.card : ℝ) := by
      have hnat : V_T ≤ d * T.card := by
        calc V_T ≤ ∑ _x ∈ T, d := Finset.sum_le_sum (fun x _ => hdeg x)
          _ = d * T.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      exact_mod_cast hnat
    have hparity : (1 / 2 - (k : ℝ) / (d : ℝ)) * (V_T : ℝ) ≤ (T.card : ℝ) / 2 := by
      have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
      have hcoef_le : (1 / 2 - (k : ℝ) / (d : ℝ)) ≤ 1 / (2 * (d : ℝ)) := by
        have hnat : d ≤ 2 * k + 1 := by omega
        have hreal : (d : ℝ) ≤ 2 * (k : ℝ) + 1 := by exact_mod_cast hnat
        have h1 : (d : ℝ) - 2 * (k : ℝ) ≤ 1 := by linarith
        rw [sub_div' (ne_of_gt hd_pos)]
        have : (1 / 2 * (d : ℝ) - (k : ℝ)) / (d : ℝ) = ((d : ℝ) - 2 * (k : ℝ)) / (2 * (d : ℝ)) := by
          field_simp [ne_of_gt hd_pos]
        rw [this]
        exact div_le_div_of_nonneg_right h1 (by positivity)
      have hcoef_nn : 0 ≤ 1 / 2 - (k : ℝ) / (d : ℝ) := by
        have hnat : 2 * k ≤ d := by omega
        have hreal : 2 * (k : ℝ) ≤ (d : ℝ) := by exact_mod_cast hnat
        rw [sub_nonneg, div_le_iff₀ hd_pos]
        linarith
      calc (1 / 2 - (k : ℝ) / (d : ℝ)) * (V_T : ℝ)
          ≤ (1 / (2 * (d : ℝ))) * ((d : ℝ) * (T.card : ℝ)) :=
            mul_le_mul hcoef_le hVT_le (Nat.cast_nonneg _) (by positivity)
        _ = (T.card : ℝ) / 2 := by field_simp [ne_of_gt hd_pos]
    have hchild_real : (T.card : ℝ) - (M_d : ℝ) ≤ ∑ x ∈ T, (pChild P x : ℝ) := by
      have h1 : (T.card : ℝ) ≤ (∑ x ∈ T, (pChild P x : ℝ)) + (M_d : ℝ) := by
        exact_mod_cast hchild_ge
      linarith
    have hab_real : (∑ x ∈ T, ((parentCount G o x : ℝ) + (pHoriz P x : ℝ))) ≤ (V_T : ℝ) / 2 := by
      have h1 : 2 * (∑ x ∈ T, ((parentCount G o x : ℝ) + (pHoriz P x : ℝ))) ≤ (V_T : ℝ) := by
        have hcast : (∑ x ∈ T, (parentCount G o x + pHoriz P x) : ℕ) =
            (∑ x ∈ T, (parentCount G o x + pHoriz P x)) := rfl
        have : ((2 * ∑ x ∈ T, (parentCount G o x + pHoriz P x) : ℕ) : ℝ) ≤ (V_T : ℝ) := by
          exact_mod_cast hab_le
        push_cast at this
        exact this
      linarith
    have hfinal_real : (T.card : ℝ) ≤ 2 * ((M_d : ℝ) + (k : ℝ) * (U : ℝ)) := by linarith
    have hfinal_nat : T.card ≤ 2 * (M_d + k * U) := by exact_mod_cast hfinal_real
    calc T.card ≤ 2 * (M_d + k * U) := hfinal_nat
      _ ≤ 2 * (M_d + k * (M_d * (r + k).choose k)) :=
          Nat.mul_le_mul_left 2 (Nat.add_le_add_left (Nat.mul_le_mul_left k hU_le) M_d)
      _ = 2 * M_d * (1 + k * (r + k).choose k) := by ring

/-! ### Theorem 1.1: Sharp sphere bound `O_d((1+t)^(k-1))` and ball bound `O_d(R^k)` -/

/-- **Theorem 1.1 (`arXiv:2612.33406`, sharp sphere & ball upper bounds)**. -/
theorem lly_sharp_sphere_and_ball_bounds_proof (d : ℕ) (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {V : Type} (G : SimpleGraph V) [∀ v : V, Fintype (G.neighborSet v)],
        G.Connected →
        (∀ v : V, Fintype.card (G.neighborSet v) ≤ d) →
        HasNonnegLLY G →
        ∀ o : V,
          (∀ t : ℕ, Set.Finite {x : V | G.dist o x = t} ∧
            ((Set.ncard {x : V | G.dist o x = t} : ℕ) : ℝ) ≤
              C * ((1 + t : ℕ) : ℝ) ^ (d / 2 - 1)) ∧
          (∀ R : ℝ, 1 ≤ R → Set.Finite {x : V | (G.dist o x : ℝ) ≤ R} ∧
            ((Set.ncard {x : V | (G.dist o x : ℝ) ≤ R} : ℕ) : ℝ) ≤
              C * R ^ (d / 2)) := by
  obtain ⟨r_d, hrd1, hrd⟩ := exists_rd_growth d hd
  set k : ℕ := d / 2
  have hk1 : 1 ≤ k := by omega
  set M_d : ℕ := (r_d + 2 * d + 1).choose (2 * d + 1)
  have hMd_pos : 1 ≤ M_d := Nat.choose_pos (by omega)
  -- Explicit constant `C_d` covering both small/large spheres and all balls `R ≥ 1`!
  set C_sph : ℝ := (1 + (d : ℝ) / 2) * ((r_d + 2 * d).choose (2 * d) : ℝ) +
    (k : ℝ) * ((d : ℝ) + 2) * (M_d : ℝ)
  set C_ball : ℝ := 2 * (M_d : ℝ) * (1 + (k : ℝ) * (2 : ℝ) ^ k)
  set C : ℝ := max (max C_sph C_ball) 1
  refine ⟨C, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro V G _ hconn hdeg hcurv o
  -- Part 1: Sphere bound `|S(o, t)| ≤ C * (1 + t)^(k - 1)` for all `t : ℕ`.
  have hsphere : ∀ t : ℕ, Set.Finite {x : V | G.dist o x = t} ∧
      ((Set.ncard {x : V | G.dist o x = t} : ℕ) : ℝ) ≤ C * ((1 + t : ℕ) : ℝ) ^ (k - 1) := by
    have hrough := (lly_rough_sphere_and_ball_bounds_proof d hd G hconn hdeg hcurv o).1
    by_cases htriv : ∀ x : V, x = o
    · intro t
      refine ⟨sphere_finite hconn o t, ?_⟩
      have hle1 : Set.ncard {x : V | G.dist o x = t} ≤ 1 := by
        have hsub : {x : V | G.dist o x = t} ⊆ {o} := fun x _ => Set.mem_singleton_iff.mpr (htriv x)
        calc Set.ncard {x : V | G.dist o x = t} ≤ Set.ncard ({o} : Set V) :=
              Set.ncard_le_ncard hsub (Set.finite_singleton o)
          _ = 1 := Set.ncard_singleton o
      have h1 : ((Set.ncard {x : V | G.dist o x = t} : ℕ) : ℝ) ≤ 1 := by exact_mod_cast hle1
      have hpow : (1 : ℝ) ≤ ((1 + t : ℕ) : ℝ) ^ (k - 1) := by
        have : (1 : ℝ) ≤ ((1 + t : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ 1 + t by omega)
        exact one_le_pow₀ this
      have hC1 : (1 : ℝ) ≤ C := le_max_right _ _
      nlinarith
    · push Not at htriv
      obtain ⟨w₀, hw₀⟩ := htriv
      have hpos : ∀ u : V, 0 < Fintype.card (G.neighborSet u) := by
        intro u
        have hne_u : ∃ w : V, w ≠ u := by
          by_cases hu : u = o
          · exact ⟨w₀, by rwa [hu]⟩
          · exact ⟨o, Ne.symm hu⟩
        obtain ⟨w, hwu⟩ := hne_u
        obtain ⟨p, _⟩ := (hconn u w).exists_walk_length_eq_dist
        cases p with
        | nil => exact (hwu rfl).elim
        | @cons _ z _ huz _ => exact card_neighborSet_pos_of_adj huz
      let _ : LinearOrder V := arbLinearOrder V
      obtain ⟨P⟩ := exists_piecePartition d hd r_d hrd1 hrd G hconn hdeg hcurv o
      classical
      set S : ℕ → Finset V := fun t => (sphere_finite hconn o t).toFinset
      set n_s : ℕ → ℕ := fun t => (S t).card
      -- `e_in t` = edges between `S(o, t - 1)` and `S(o, t)` = `∑ x ∈ S t, parentCount G o x`.
      set e_in : ℕ → ℕ := fun t => ∑ x ∈ S t, parentCount G o x
      set Z : ℕ → ℝ := fun t => (n_s t : ℝ) + (e_in t : ℝ) / 2
      -- Step A: For every `t ≥ r_d`, contracting recurrence `Z (t + 1) ≤ (1 - 1/(d+2)) Z t + k * u_t`.
      have hcontract : ∀ t : ℕ, r_d ≤ t →
          Z (t + 1) ≤ (1 - 1 / ((d : ℝ) + 2)) * Z t +
            (k : ℝ) * ((M_d * (t + k - 1).choose (k - 1) : ℕ) : ℝ) := by
        intro t ht
        set V_t : ℕ := ∑ x ∈ S t, Fintype.card (G.neighborSet x)
        set e_out : ℕ := ∑ x ∈ S t, childCountIn G o Set.univ x
        set l_t : ℕ := ∑ x ∈ S t, pHoriz P x
        set u_t : ℕ := ((S t).filter (fun x => pRankSum P x < k)).card
        -- 1. `∑ x ∈ S t, pChild P x = n_s (t + 1)` (every `y ∈ S (t + 1)` has `dist > r_d`, so not a root!).
        have hsum_c : (∑ x ∈ S t, pChild P x) = n_s (t + 1) := by
          have hbij_card : (S (t + 1)).card =
              ((S t).sigma (fun x => Finset.univ.filter (fun z : G.neighborSet x =>
                IsTreeChild G o (P.rem (pIdx P x)) (P.root (pIdx P x)) x z.1))).card := by
            have hex_par : ∀ y ∈ S (t + 1), ∃ x ∈ S t, ∃ hxy : G.Adj x y,
                IsTreeChild G o (P.rem (pIdx P x)) (P.root (pIdx P x)) x y := by
              intro y hy
              have hy_dist : G.dist o y = t + 1 := by
                rw [Set.Finite.mem_toFinset] at hy; exact hy
              have hy_ne : y ≠ P.root (pIdx P y) := by
                intro heq
                have := P.root_dist_lt (pIdx P y)
                rw [← heq] at this; omega
              obtain ⟨x, htc, _⟩ := exists_unique_treeParent (mem_piece_pIdx P y) hy_ne
              obtain ⟨hxy, hdist, _⟩ := isTreeChild_adj_dist htc
              have hx_idx : pIdx P x = pIdx P y := pIdx_eq_of_mem P htc.1
              have hxS : x ∈ S t := by
                simp only [S, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]; omega
              exact ⟨x, hxS, hxy, by simpa [hx_idx] using htc⟩
            refine Finset.card_bij
              (fun y hy =>
                let x := Classical.choose (hex_par y hy)
                let hxy := Classical.choose (Classical.choose_spec (hex_par y hy)).2
                ⟨x, ⟨y, hxy⟩⟩)
              (fun y hy => by
                simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and]
                have hx := Classical.choose_spec (hex_par y hy)
                have hxy := Classical.choose_spec hx.2
                exact ⟨hx.1, hxy⟩)
              (fun y₁ hy₁ y₂ hy₂ heq => by
                exact congrArg (fun p : (x : V) × G.neighborSet x => p.2.1) heq)
              (fun p hp => by
                simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hp
                obtain ⟨hxS, htc⟩ := hp
                have hx_dist : G.dist o p.1 = t := by
                  rw [Set.Finite.mem_toFinset] at hxS; exact hxS
                obtain ⟨_, hdist_y, _⟩ := isTreeChild_adj_dist htc
                have hyS : p.2.1 ∈ S (t + 1) := by
                  simp only [S, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]; omega
                refine ⟨p.2.1, hyS, ?_⟩
                set x' := Classical.choose (hex_par p.2.1 hyS)
                have hx' := Classical.choose_spec (hex_par p.2.1 hyS)
                have htc' := Classical.choose_spec hx'.2
                have hy_idx : pIdx P p.2.1 = pIdx P p.1 := pIdx_eq_of_mem P htc.2.1
                have hy_idx' : pIdx P p.2.1 = pIdx P x' := pIdx_eq_of_mem P htc'.2.1
                have hidx_eq : pIdx P x' = pIdx P p.1 := hy_idx'.symm.trans hy_idx
                have hne_root : p.2.1 ≠ P.root (pIdx P p.1) := by
                  intro heq
                  have := P.root_dist_lt (pIdx P p.1)
                  rw [← heq] at this; omega
                have hx_eq : x' = p.1 := by
                  have hu := exists_unique_treeParent (G := G) (o := o) (F := P.rem (pIdx P p.1))
                    (v := P.root (pIdx P p.1)) htc.2.1 hne_root
                  have htc'_cast : IsTreeChild G o (P.rem (pIdx P p.1)) (P.root (pIdx P p.1)) x' p.2.1 := by
                    change IsTreeChild G o (P.rem (pIdx P x')) (P.root (pIdx P x')) x' p.2.1 at htc'
                    simpa [hidx_eq] using htc'
                  exact hu.unique htc'_cast htc
                have hpair : ∀ (a b : V) (ha : a = b) (y : V) (h1 : G.Adj a y) (h2 : G.Adj b y),
                    (⟨a, ⟨y, h1⟩⟩ : (i : V) × G.neighborSet i) = ⟨b, ⟨y, h2⟩⟩ := by
                  rintro a _ rfl y h1 h2; rfl
                exact hpair _ _ hx_eq _ _ _)
          rw [Finset.card_sigma] at hbij_card
          exact hbij_card.symm
        -- 2. `e_out = e_in (t + 1)`.
        have he_out_eq : e_out = e_in (t + 1) := by
          have h := sum_childCountIn_sphere_eq_sum_parentCount_next hconn o
            (F := Set.univ) (fun _ _ _ _ _ => Set.mem_univ _) t
          have hS1 : (sphere_finite hconn o t).toFinset.filter (· ∈ (Set.univ : Set V)) = S t := by
            ext x; simp [S]
          have hS2 : (sphere_finite hconn o (t + 1)).toFinset.filter (· ∈ (Set.univ : Set V)) = S (t + 1) := by
            ext x; simp [S]
          rw [hS1, hS2] at h
          exact h
        -- 3. `V_t = e_in t + e_out + 2 * l_t`.
        have hVt_eq : V_t = e_in t + e_out + 2 * l_t := by
          have h2l := two_mul_sum_pHoriz P (T := S t) (fun x hx y _ hdist => by
            simp only [S, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hx ⊢; omega)
          have hhor_deg : ∀ x ∈ S t,
              (∑ y ∈ S t, if G.Adj x y ∧ G.dist o y = G.dist o x then 1 else 0) =
              (Finset.univ.filter (fun z : G.neighborSet x => G.dist o z.1 = G.dist o x)).card := by
            intro x hx
            have hxd : G.dist o x = t := by rw [Set.Finite.mem_toFinset] at hx; exact hx
            have hbij : (S t |>.filter fun y => G.Adj x y ∧ G.dist o y = G.dist o x).card =
                (Finset.univ.filter (fun z : G.neighborSet x => G.dist o z.1 = G.dist o x)).card := by
              refine Finset.card_bij (fun y hy => ⟨y, (Finset.mem_filter.mp hy).2.1⟩)
                (fun y hy => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2.2⟩)
                (fun _ _ _ _ h => congrArg Subtype.val h)
                (fun z hz => ⟨z.1, Finset.mem_filter.mpr ⟨by
                  simp only [S, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
                  have := (Finset.mem_filter.mp hz).2; omega, z.2, (Finset.mem_filter.mp hz).2⟩, rfl⟩)
            rw [← Finset.card_filter]
            exact hbij
          have h2l' : 2 * l_t = ∑ x ∈ S t,
              (Finset.univ.filter (fun z : G.neighborSet x => G.dist o z.1 = G.dist o x)).card := by
            rw [h2l]; exact Finset.sum_congr rfl hhor_deg
          have hpt_deg : ∀ x ∈ S t,
              Fintype.card (G.neighborSet x) =
              parentCount G o x + childCountIn G o Set.univ x +
              (Finset.univ.filter (fun z : G.neighborSet x => G.dist o z.1 = G.dist o x)).card := by
            intro x _
            unfold parentCount childCountIn
            rw [← Finset.card_univ]
            have hsplit : (Finset.univ : Finset (G.neighborSet x)) =
                (Finset.univ.filter (fun z : G.neighborSet x => G.dist o z.1 + 1 = G.dist o x)) ∪
                (Finset.univ.filter (fun z : G.neighborSet x => G.dist o z.1 = G.dist o x + 1 ∧ z.1 ∈ Set.univ)) ∪
                (Finset.univ.filter (fun z : G.neighborSet x => G.dist o z.1 = G.dist o x)) := by
              ext z
              simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, Set.mem_univ, and_true, true_iff]
              have := dist_adj_diff_le_one hconn o z.2
              omega
            have hd1 : Disjoint
                (Finset.univ.filter (fun z : G.neighborSet x => G.dist o z.1 + 1 = G.dist o x))
                (Finset.univ.filter (fun z : G.neighborSet x => G.dist o z.1 = G.dist o x + 1 ∧ z.1 ∈ Set.univ)) := by
              rw [Finset.disjoint_left]; intro z h1 h2
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
            have hd2 : Disjoint
                ((Finset.univ.filter (fun z : G.neighborSet x => G.dist o z.1 + 1 = G.dist o x)) ∪
                 (Finset.univ.filter (fun z : G.neighborSet x => G.dist o z.1 = G.dist o x + 1 ∧ z.1 ∈ Set.univ)))
                (Finset.univ.filter (fun z : G.neighborSet x => G.dist o z.1 = G.dist o x)) := by
              rw [Finset.disjoint_left]; intro z h1 h2
              simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
              rcases h1 with h1 | h1 <;> omega
            conv_lhs => rw [hsplit]
            rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]
            convert rfl
          calc V_t = ∑ x ∈ S t, (parentCount G o x + childCountIn G o Set.univ x +
                (Finset.univ.filter (fun z : G.neighborSet x => G.dist o z.1 = G.dist o x)).card) :=
                Finset.sum_congr rfl hpt_deg
            _ = e_in t + e_out + 2 * l_t := by
                rw [Finset.sum_add_distrib, Finset.sum_add_distrib, h2l']
        -- 4. `u_t ≤ M_d * C(t + k - 1, k - 1)`.
        have hu_le : u_t ≤ M_d * (t + k - 1).choose (k - 1) := by
          have hu_eq : u_t = Set.ncard {x : V | G.dist o x = t ∧ pRankSum P x < k} := by
            have hfin : Set.Finite {x : V | G.dist o x = t ∧ pRankSum P x < k} :=
              (sphere_finite hconn o t).subset (fun _ h => h.1)
            rw [Set.ncard_eq_toFinset_card _ hfin]
            change ({x ∈ S t | pRankSum P x < k}).card = hfin.toFinset.card
            congr 1; ext x; simp [S]
          rw [hu_eq]
          exact le_trans (card_sphere_lowRank_le P hconn t k hk1) (Nat.mul_le_mul_right _ P.N_le)
        -- 5. Sum Eq. (3.2) over `S t`.
        have hsum_eq32 :
            (n_s (t + 1) : ℝ) + ((k : ℝ) / (d : ℝ)) * (V_t : ℝ) - (k : ℝ) * (u_t : ℝ) ≤
            (e_in t : ℝ) + (l_t : ℝ) := by
          have hsum_main := Finset.sum_le_sum (s := S t) (fun x _ =>
            main_vertex_ineq P hconn (by omega) hdeg hcurv hpos x)
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum_main
          have hc_cast : (∑ x ∈ S t, (pChild P x : ℝ)) = (n_s (t + 1) : ℝ) := by
            exact_mod_cast hsum_c
          have ha_cast : (∑ x ∈ S t, (parentCount G o x : ℝ)) = (e_in t : ℝ) := by simp [e_in]
          have hb_cast : (∑ x ∈ S t, (pHoriz P x : ℝ)) = (l_t : ℝ) := by simp [l_t]
          have hrank_lb :
              ((k : ℝ) / (d : ℝ)) * (V_t : ℝ) - (k : ℝ) * (u_t : ℝ) ≤
              ∑ x ∈ S t, (pRankSum P x : ℝ) * (Fintype.card (G.neighborSet x) : ℝ) / (d : ℝ) := by
            have hpt : ∀ x ∈ S t,
                ((k : ℝ) / (d : ℝ)) * (Fintype.card (G.neighborSet x) : ℝ) -
                (if pRankSum P x < k then (k : ℝ) else 0) ≤
                (pRankSum P x : ℝ) * (Fintype.card (G.neighborSet x) : ℝ) / (d : ℝ) := by
              intro x _
              by_cases hlt : pRankSum P x < k
              · simp only [hlt, ↓reduceIte]
                have hDx_le : (Fintype.card (G.neighborSet x) : ℝ) ≤ (d : ℝ) := by exact_mod_cast hdeg x
                have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
                have h1 : ((k : ℝ) / (d : ℝ)) * (Fintype.card (G.neighborSet x) : ℝ) ≤ (k : ℝ) := by
                  rw [div_mul_eq_mul_div, div_le_iff₀ hd_pos]; nlinarith [Nat.cast_nonneg (α := ℝ) k]
                have h2 : (0 : ℝ) ≤ (pRankSum P x : ℝ) * (Fintype.card (G.neighborSet x) : ℝ) / (d : ℝ) := by positivity
                linarith
              · simp only [hlt, ↓reduceIte, sub_zero]
                have hk_le : (k : ℝ) ≤ (pRankSum P x : ℝ) := by exact_mod_cast (not_lt.mp hlt)
                rw [div_mul_eq_mul_div]
                exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hk_le (Nat.cast_nonneg _)) (by positivity)
            have hsum_pt := Finset.sum_le_sum hpt
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum_pt
            have hVt_c : (∑ x ∈ S t, (Fintype.card (G.neighborSet x) : ℝ)) = (V_t : ℝ) := by simp [V_t]
            have hut_c : (∑ x ∈ S t, if pRankSum P x < k then (k : ℝ) else 0) = (k : ℝ) * (u_t : ℝ) := by
              rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul, mul_comm]
            rw [hVt_c, hut_c] at hsum_pt
            exact hsum_pt
          linarith
        -- 6. Derive `Z (t + 1) ≤ Z t - n_s t / 2 + k * u_t` and `Z t ≤ (1 + d/2) n_s t`.
        have hVt_real : (V_t : ℝ) = (e_in t : ℝ) + (e_in (t + 1) : ℝ) + 2 * (l_t : ℝ) := by
          have : V_t = e_in t + e_in (t + 1) + 2 * l_t := by rw [← he_out_eq]; exact hVt_eq
          exact_mod_cast this
        have hVt_le : (V_t : ℝ) ≤ (d : ℝ) * (n_s t : ℝ) := by
          have hnat : V_t ≤ d * n_s t := by
            calc V_t ≤ ∑ _x ∈ S t, d := Finset.sum_le_sum (fun x _ => hdeg x)
              _ = d * n_s t := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
          exact_mod_cast hnat
        have hparity : (1 / 2 - (k : ℝ) / (d : ℝ)) * (V_t : ℝ) ≤ (n_s t : ℝ) / 2 := by
          have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
          have hcoef_le : (1 / 2 - (k : ℝ) / (d : ℝ)) ≤ 1 / (2 * (d : ℝ)) := by
            have hnat : d ≤ 2 * k + 1 := by omega
            have hreal : (d : ℝ) ≤ 2 * (k : ℝ) + 1 := by exact_mod_cast hnat
            have h1 : (d : ℝ) - 2 * (k : ℝ) ≤ 1 := by linarith
            have : (1 / 2 - (k : ℝ) / (d : ℝ)) = ((d : ℝ) - 2 * (k : ℝ)) / (2 * (d : ℝ)) := by
              field_simp [ne_of_gt hd_pos]
            rw [this]
            exact div_le_div_of_nonneg_right h1 (by positivity)
          have hcoef_nn : 0 ≤ 1 / 2 - (k : ℝ) / (d : ℝ) := by
            have hnat : 2 * k ≤ d := by omega
            have hreal : 2 * (k : ℝ) ≤ (d : ℝ) := by exact_mod_cast hnat
            rw [sub_nonneg, div_le_iff₀ hd_pos]; linarith
          calc (1 / 2 - (k : ℝ) / (d : ℝ)) * (V_t : ℝ)
              ≤ (1 / (2 * (d : ℝ))) * ((d : ℝ) * (n_s t : ℝ)) :=
                mul_le_mul hcoef_le hVt_le (Nat.cast_nonneg _) (by positivity)
            _ = (n_s t : ℝ) / 2 := by field_simp [ne_of_gt hd_pos]
        have hZ_step1 : Z (t + 1) ≤ Z t - (n_s t : ℝ) / 2 + (k : ℝ) * (u_t : ℝ) := by
          dsimp only [Z]; linarith
        have hein_le : (e_in t : ℝ) ≤ (d : ℝ) * (n_s t : ℝ) := by
          have : e_in t ≤ V_t := by omega
          have hr : (e_in t : ℝ) ≤ (V_t : ℝ) := by exact_mod_cast this
          linarith
        have hZ_le_n : Z t ≤ (1 + (d : ℝ) / 2) * (n_s t : ℝ) := by
          dsimp only [Z]; linarith
        have hn_ge_Z : Z t / ((d : ℝ) + 2) ≤ (n_s t : ℝ) / 2 := by
          have hd2_pos : (0 : ℝ) < (d : ℝ) + 2 := by positivity
          rw [div_le_iff₀ hd2_pos]
          have : (n_s t : ℝ) / 2 * ((d : ℝ) + 2) = (1 + (d : ℝ) / 2) * (n_s t : ℝ) := by ring
          linarith
        have hu_real : (u_t : ℝ) ≤ ((M_d * (t + k - 1).choose (k - 1) : ℕ) : ℝ) := by
          exact_mod_cast hu_le
        have hZ_contract : Z (t + 1) ≤ (1 - 1 / ((d : ℝ) + 2)) * Z t + (k : ℝ) * (u_t : ℝ) := by
          have : (1 - 1 / ((d : ℝ) + 2)) * Z t = Z t - Z t / ((d : ℝ) + 2) := by ring
          linarith
        nlinarith [Nat.cast_nonneg (α := ℝ) k]
      -- Step B: By induction on `m : ℕ`, for `t = r_d + m`, `Z t ≤ Z r_d + k(d+2) M_d C(t + k - 1, k - 1)`.
      have hZ_bound : ∀ m : ℕ,
          Z (r_d + m) ≤ Z r_d +
            (k : ℝ) * ((d : ℝ) + 2) * (M_d : ℝ) * (((r_d + m + k - 1).choose (k - 1) : ℕ) : ℝ) := by
        intro m
        induction m with
        | zero =>
          simp only [add_zero]
          have : (0 : ℝ) ≤ (k : ℝ) * ((d : ℝ) + 2) * (M_d : ℝ) *
              (((r_d + k - 1).choose (k - 1) : ℕ) : ℝ) := by positivity
          linarith
        | succ s ih =>
          have hstep := hcontract (r_d + s) (by omega)
          have hZ_nn : 0 ≤ Z r_d := by dsimp only [Z]; positivity
          have hcoef_nn : 0 ≤ 1 - 1 / ((d : ℝ) + 2) := by
            have hd2 : (1 : ℝ) ≤ (d : ℝ) + 2 := by linarith
            rw [sub_nonneg, div_le_one (by positivity)]; exact hd2
          have hch_mono : (((r_d + s + k - 1).choose (k - 1) : ℕ) : ℝ) ≤
              (((r_d + (s + 1) + k - 1).choose (k - 1) : ℕ) : ℝ) := by
            exact_mod_cast Nat.choose_le_choose (k - 1) (by omega)
          have h1 : Z (r_d + (s + 1)) ≤
              (1 - 1 / ((d : ℝ) + 2)) *
                (Z r_d + (k : ℝ) * ((d : ℝ) + 2) * (M_d : ℝ) *
                  (((r_d + s + k - 1).choose (k - 1) : ℕ) : ℝ)) +
              (k : ℝ) * ((M_d * (r_d + s + k - 1).choose (k - 1) : ℕ) : ℝ) := by
            have hadd : r_d + (s + 1) = r_d + s + 1 := by omega
            rw [hadd]
            exact le_trans hstep (add_le_add (mul_le_mul_of_nonneg_left ih hcoef_nn) (le_refl _))
          have hcancel :
              (1 - 1 / ((d : ℝ) + 2)) *
                ((k : ℝ) * ((d : ℝ) + 2) * (M_d : ℝ) * (((r_d + s + k - 1).choose (k - 1) : ℕ) : ℝ)) +
              (k : ℝ) * ((M_d * (r_d + s + k - 1).choose (k - 1) : ℕ) : ℝ) =
              (k : ℝ) * ((d : ℝ) + 2) * (M_d : ℝ) * (((r_d + s + k - 1).choose (k - 1) : ℕ) : ℝ) := by
            have hd2_ne : (d : ℝ) + 2 ≠ 0 := by positivity
            push_cast
            field_simp [hd2_ne]
            ring
          have hZ_shrink : (1 - 1 / ((d : ℝ) + 2)) * Z r_d ≤ Z r_d := by
            have : (1 - 1 / ((d : ℝ) + 2)) ≤ 1 := by
              have : (0 : ℝ) ≤ 1 / ((d : ℝ) + 2) := by positivity
              linarith
            nlinarith
          have hmon : (k : ℝ) * ((d : ℝ) + 2) * (M_d : ℝ) * (((r_d + s + k - 1).choose (k - 1) : ℕ) : ℝ) ≤
              (k : ℝ) * ((d : ℝ) + 2) * (M_d : ℝ) * (((r_d + (s + 1) + k - 1).choose (k - 1) : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_left hch_mono (by positivity)
          linarith
      -- Bound `Z r_d ≤ (1 + d/2) * C(r_d + 2d, 2d)`.
      have hZ_init : Z r_d ≤ (1 + (d : ℝ) / 2) * ((r_d + 2 * d).choose (2 * d) : ℝ) := by
        have hein_le : e_in r_d ≤ d * n_s r_d := by
          calc e_in r_d ≤ ∑ _x ∈ S r_d, d := Finset.sum_le_sum (fun x _ => by
                calc parentCount G o x ≤ Fintype.card (G.neighborSet x) := by
                      unfold parentCount; exact Finset.card_filter_le _ _
                  _ ≤ d := hdeg x)
            _ = d * n_s r_d := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        have hr_in : (e_in r_d : ℝ) ≤ (d : ℝ) * (n_s r_d : ℝ) := by exact_mod_cast hein_le
        have hns_le : (n_s r_d : ℝ) ≤ ((r_d + 2 * d).choose (2 * d) : ℝ) := by
          have := (hrough r_d).2
          rw [Set.ncard_eq_toFinset_card _ (sphere_finite hconn o r_d)] at this
          exact_mod_cast this
        dsimp only [Z]
        nlinarith
      -- Finish for all `t : ℕ` (both `t < r_d` and `t ≥ r_d`).
      intro t
      refine ⟨sphere_finite hconn o t, ?_⟩
      have hpow_ge1 : (1 : ℝ) ≤ ((1 + t : ℕ) : ℝ) ^ (k - 1) :=
        one_le_pow₀ (by exact_mod_cast (show 1 ≤ 1 + t by omega))
      have hCsph_le : C_sph ≤ C := le_trans (le_max_left _ _) (le_max_left _ _)
      by_cases htr : t < r_d
      · have h1 : ((Set.ncard {x : V | G.dist o x = t} : ℕ) : ℝ) ≤ ((r_d + 2 * d).choose (2 * d) : ℝ) := by
          exact_mod_cast le_trans (hrough t).2 (Nat.choose_le_choose (2 * d) (by omega))
        have h2 : ((r_d + 2 * d).choose (2 * d) : ℝ) ≤ C_sph := by
          dsimp only [C_sph]
          have hnn1 : (0 : ℝ) ≤ (d : ℝ) / 2 * ((r_d + 2 * d).choose (2 * d) : ℝ) := by positivity
          have hnn2 : (0 : ℝ) ≤ (k : ℝ) * ((d : ℝ) + 2) * (M_d : ℝ) := by positivity
          linarith
        have hC_nn : 0 ≤ C := le_trans zero_le_one (le_max_right _ _)
        nlinarith
      · set m := t - r_d
        have htm : t = r_d + m := by omega
        have hZt := hZ_bound m
        rw [← htm] at hZt
        have hns_le_Z : ((Set.ncard {x : V | G.dist o x = t} : ℕ) : ℝ) ≤ Z t := by
          rw [Set.ncard_eq_toFinset_card _ (sphere_finite hconn o t)]
          dsimp only [Z, n_s]; linarith [Nat.cast_nonneg (α := ℝ) (e_in t)]
        have hch_le : (((t + k - 1).choose (k - 1) : ℕ) : ℝ) ≤ ((1 + t : ℕ) : ℝ) ^ (k - 1) := by
          have hnat : (t + k - 1).choose (k - 1) ≤ (1 + t) ^ (k - 1) := by
            have heq : t + k - 1 = t + (k - 1) := by omega
            rw [heq]; exact choose_add_le_pow t (k - 1)
          exact_mod_cast hnat
        have hstep : Z t ≤ C_sph * ((1 + t : ℕ) : ℝ) ^ (k - 1) := by
          dsimp only [C_sph]
          have h1 : (1 + (d : ℝ) / 2) * ((r_d + 2 * d).choose (2 * d) : ℝ) ≤
              (1 + (d : ℝ) / 2) * ((r_d + 2 * d).choose (2 * d) : ℝ) * ((1 + t : ℕ) : ℝ) ^ (k - 1) := by
            nlinarith [show (0 : ℝ) ≤ (1 + (d : ℝ) / 2) * ((r_d + 2 * d).choose (2 * d) : ℝ) by positivity]
          have h2 : (k : ℝ) * ((d : ℝ) + 2) * (M_d : ℝ) * (((t + k - 1).choose (k - 1) : ℕ) : ℝ) ≤
              (k : ℝ) * ((d : ℝ) + 2) * (M_d : ℝ) * ((1 + t : ℕ) : ℝ) ^ (k - 1) :=
            mul_le_mul_of_nonneg_left hch_le (by positivity)
          linarith
        exact le_trans hns_le_Z (le_trans hstep (mul_le_mul_of_nonneg_right hCsph_le (by positivity)))
  -- Part 2: Ball bound `|B(o, R)| ≤ C * R^k` for all `R ≥ 1` (directly from Appendix A!).
  refine ⟨hsphere, fun R hR => ?_⟩
  rw [real_ball_eq_nat_ball G o (by linarith)]
  set r : ℕ := ⌊R⌋₊
  have hr1 : 1 ≤ r := Nat.le_floor (by simpa using hR)
  have hr_le_R : (r : ℝ) ≤ R := Nat.floor_le (by linarith)
  have hdir := lly_explicit_direct_ball_bound_proof d hd r_d hrd1 hrd G hconn hdeg hcurv o r hr1
  refine ⟨hdir.1, ?_⟩
  have hch_le : (r + k).choose k ≤ (2 * r) ^ k := by
    have h1 : (r + k).choose k ≤ (1 + r) ^ k := choose_add_le_pow r k
    exact le_trans h1 (Nat.pow_le_pow_left (by omega) k)
  have hnat_bound : Set.ncard {x : V | G.dist o x ≤ r} ≤ 2 * M_d * (1 + k * (2 * r) ^ k) :=
    le_trans hdir.2 (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_left k hch_le) 1))
  have hreal_bound : ((Set.ncard {x : V | G.dist o x ≤ r} : ℕ) : ℝ) ≤
      2 * (M_d : ℝ) * (1 + (k : ℝ) * ((2 : ℝ) * (r : ℝ)) ^ k) := by
    exact_mod_cast hnat_bound
  have h1_le_Rk : (1 : ℝ) ≤ R ^ k := one_le_pow₀ hR
  have hrk_le_Rk : (r : ℝ) ^ k ≤ R ^ k := pow_le_pow_left₀ (Nat.cast_nonneg _) hr_le_R k
  have hCball_le : C_ball ≤ C := le_trans (le_max_right _ _) (le_max_left _ _)
  have hstep : 2 * (M_d : ℝ) * (1 + (k : ℝ) * ((2 : ℝ) * (r : ℝ)) ^ k) ≤ C_ball * R ^ k := by
    dsimp only [C_ball]
    rw [mul_pow]
    have h1 : (1 : ℝ) + (k : ℝ) * ((2 : ℝ) ^ k * (r : ℝ) ^ k) ≤
        (1 + (k : ℝ) * (2 : ℝ) ^ k) * R ^ k := by
      have : (k : ℝ) * ((2 : ℝ) ^ k * (r : ℝ) ^ k) ≤ (k : ℝ) * (2 : ℝ) ^ k * R ^ k := by
        have hnn : (0 : ℝ) ≤ (k : ℝ) * (2 : ℝ) ^ k := by positivity
        nlinarith
      nlinarith
    have h2Md : (0 : ℝ) ≤ 2 * (M_d : ℝ) := by positivity
    nlinarith
  exact le_trans hreal_bound (le_trans hstep (mul_le_mul_of_nonneg_right hCball_le (by positivity)))

end

end LLYCurvatureGrowth
