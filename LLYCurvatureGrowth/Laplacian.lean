module

public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Tactic

public section

namespace LLYCurvatureGrowth

noncomputable section

/-- Optimal-transport formulation of nonnegative Lin--Lu--Yau curvature `κ_LLY(x, y) ≥ 0`
for lazy simple random walk on a connected locally finite simple graph `G`. -/
abbrev HasNonnegLLY {V : Type} (G : SimpleGraph V)
    [∀ v : V, Fintype (G.neighborSet v)] : Prop :=
  ∀ (x y : V), G.Adj x y →
    ∀ δ : ℝ, 0 < δ → ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∃ π : Option (G.neighborSet x) → Option (G.neighborSet y) → ℝ,
        (∀ a b, 0 ≤ π a b) ∧
        (∀ a, (∑ b : Option (G.neighborSet y), π a b) =
          match a with
          | none => 1 - ε
          | some _ => ε / (Fintype.card (G.neighborSet x) : ℝ)) ∧
        (∀ b, (∑ a : Option (G.neighborSet x), π a b) =
          match b with
          | none => 1 - ε
          | some _ => ε / (Fintype.card (G.neighborSet y) : ℝ)) ∧
        (∑ a : Option (G.neighborSet x), ∑ b : Option (G.neighborSet y),
          π a b * (G.dist (Option.elim a x Subtype.val) (Option.elim b y Subtype.val) : ℝ)) ≤
        1 + δ * ε

/-- Normalized simple-random-walk graph Laplacian `L h x = (1 / D_x) ∑_{z ~ x} (h z - h x)`. -/
@[expose] def graphLaplacian {V : Type} (G : SimpleGraph V)
    [∀ v : V, Fintype (G.neighborSet v)] (h : V → ℝ) (x : V) : ℝ :=
  (∑ z : G.neighborSet x, (h z.1 - h x)) / (Fintype.card (G.neighborSet x) : ℝ)

/-! ### Graph distance helpers -/

lemma dist_eq_zero_iff_of_conn {V : Type} {G : SimpleGraph V} (hconn : G.Connected) {u v : V} :
    G.dist u v = 0 ↔ u = v := by
  constructor
  · intro h0
    obtain ⟨p, hp⟩ := (hconn u v).exists_walk_length_eq_dist
    rw [h0] at hp
    exact SimpleGraph.Walk.eq_of_length_eq_zero hp
  · rintro rfl
    exact G.dist_self

lemma dist_of_adj {V : Type} {G : SimpleGraph V} (hconn : G.Connected) {u v : V}
    (huv : G.Adj u v) : G.dist u v = 1 := by
  have hle : G.dist u v ≤ 1 := by
    have := G.dist_le (SimpleGraph.Walk.cons huv SimpleGraph.Walk.nil)
    simpa using this
  have hne : G.dist u v ≠ 0 := by
    intro h0
    exact G.ne_of_adj huv ((dist_eq_zero_iff_of_conn hconn).mp h0)
  omega

lemma dist_triangle_conn {V : Type} {G : SimpleGraph V} (hconn : G.Connected) (u v w : V) :
    G.dist u w ≤ G.dist u v + G.dist v w := by
  obtain ⟨p, hp⟩ := (hconn u v).exists_walk_length_eq_dist
  obtain ⟨q, hq⟩ := (hconn v w).exists_walk_length_eq_dist
  have h := G.dist_le (p.append q)
  rw [SimpleGraph.Walk.length_append, hp, hq] at h
  exact h

lemma dist_adj_diff_le_one {V : Type} {G : SimpleGraph V} (hconn : G.Connected) (o : V)
    {u v : V} (huv : G.Adj u v) :
    G.dist o u ≤ G.dist o v + 1 ∧ G.dist o v ≤ G.dist o u + 1 := by
  constructor
  · calc G.dist o u ≤ G.dist o v + G.dist v u := dist_triangle_conn hconn o v u
      _ = G.dist o v + 1 := by rw [dist_of_adj hconn huv.symm]
  · calc G.dist o v ≤ G.dist o u + G.dist u v := dist_triangle_conn hconn o u v
      _ = G.dist o u + 1 := by rw [dist_of_adj hconn huv]

lemma exists_parent_of_dist_pos {V : Type} {G : SimpleGraph V} (hconn : G.Connected) (o : V)
    {x : V} (hx : 0 < G.dist o x) :
    ∃ z : V, G.Adj x z ∧ G.dist o z + 1 = G.dist o x := by
  obtain ⟨p, hp⟩ := (hconn o x).exists_walk_length_eq_dist
  have hrev_len : p.reverse.length = G.dist o x := by
    rw [SimpleGraph.Walk.length_reverse, hp]
  cases hq : p.reverse with
  | nil =>
    rw [G.dist_self] at hx
    omega
  | @cons _ z _ hxz q =>
    rw [hq] at hrev_len
    simp only [SimpleGraph.Walk.length_cons] at hrev_len
    have hle : G.dist o z ≤ q.length := by
      rw [G.dist_comm]
      exact G.dist_le q
    have hge := (dist_adj_diff_le_one hconn o hxz).1
    exact ⟨z, hxz, by omega⟩

lemma one_lipschitz_walk {V : Type} {G : SimpleGraph V}
    (h : V → ℝ) (hlip : ∀ u v : V, G.Adj u v → |h u - h v| ≤ 1) {a b : V} (p : G.Walk a b) :
    |h a - h b| ≤ (p.length : ℝ) := by
  induction p with
  | nil => simp
  | @cons a b c hab q ih =>
    simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
    have h1 : |h a - h b| ≤ 1 := hlip a b hab
    have htri : |h a - h c| ≤ |h a - h b| + |h b - h c| := by
      have : h a - h c = (h a - h b) + (h b - h c) := by ring
      rw [this]
      exact abs_add_le _ _
    linarith

lemma one_lipschitz_dist {V : Type} {G : SimpleGraph V} (hconn : G.Connected)
    (h : V → ℝ) (hlip : ∀ u v : V, G.Adj u v → |h u - h v| ≤ 1) (u v : V) :
    |h u - h v| ≤ (G.dist u v : ℝ) := by
  obtain ⟨p, hp⟩ := (hconn u v).exists_walk_length_eq_dist
  rw [← hp]
  exact one_lipschitz_walk h hlip p

lemma card_neighborSet_pos_of_adj {V : Type} {G : SimpleGraph V}
    [∀ v : V, Fintype (G.neighborSet v)] {x y : V} (hxy : G.Adj x y) :
    0 < Fintype.card (G.neighborSet x) :=
  Fintype.card_pos_iff.mpr ⟨⟨y, hxy⟩⟩

/-- **Equation (2.1) (`arXiv:2612.33406`)**: Laplacian comparison for `1`-Lipschitz functions
under nonnegative Lin--Lu--Yau curvature. -/
theorem lly_laplacian_comparison_proof {V : Type} (G : SimpleGraph V)
    [∀ v : V, Fintype (G.neighborSet v)]
    (hconn : G.Connected) (hcurv : HasNonnegLLY G)
    {x y : V} (hxy : G.Adj x y)
    (h : V → ℝ) (hlip : ∀ u v : V, G.Adj u v → |h u - h v| ≤ 1)
    (hstep : h y - h x = 1) :
    graphLaplacian G h y ≤ graphLaplacian G h x := by
  have hDx_pos : (0 : ℝ) < (Fintype.card (G.neighborSet x) : ℝ) := by
    exact_mod_cast card_neighborSet_pos_of_adj hxy
  have hDy_pos : (0 : ℝ) < (Fintype.card (G.neighborSet y) : ℝ) := by
    exact_mod_cast card_neighborSet_pos_of_adj hxy.symm
  by_contra hlt
  push Not at hlt
  set δ : ℝ := (graphLaplacian G h y - graphLaplacian G h x) / 2
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  obtain ⟨ε₀, hε₀, hπ_ex⟩ := hcurv x y hxy δ hδ
  set ε : ℝ := min (ε₀ / 2) (1 / 2)
  have hε_pos : 0 < ε := lt_min (by linarith) (by norm_num)
  have hε_lt : ε < ε₀ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  obtain ⟨π, hπ_nn, hmarg_x, hmarg_y, hcost⟩ := hπ_ex ε hε_pos hε_lt
  have hdiff_le :
      (∑ a : Option (G.neighborSet x), ∑ b : Option (G.neighborSet y),
        π a b * (h (Option.elim b y Subtype.val) - h (Option.elim a x Subtype.val))) ≤
      1 + δ * ε := by
    refine le_trans ?_ hcost
    apply Finset.sum_le_sum; intro a _
    apply Finset.sum_le_sum; intro b _
    apply mul_le_mul_of_nonneg_left _ (hπ_nn a b)
    calc h (Option.elim b y Subtype.val) - h (Option.elim a x Subtype.val)
        ≤ |h (Option.elim b y Subtype.val) - h (Option.elim a x Subtype.val)| := le_abs_self _
      _ = |h (Option.elim a x Subtype.val) - h (Option.elim b y Subtype.val)| := abs_sub_comm _ _
      _ ≤ (G.dist (Option.elim a x Subtype.val) (Option.elim b y Subtype.val) : ℝ) :=
          one_lipschitz_dist hconn h hlip _ _
  have hexp_y :
      (∑ a : Option (G.neighborSet x), ∑ b : Option (G.neighborSet y),
        π a b * h (Option.elim b y Subtype.val)) =
      h y + ε * graphLaplacian G h y := by
    rw [Finset.sum_comm]
    have hinner : ∀ b : Option (G.neighborSet y),
        (∑ a : Option (G.neighborSet x), π a b * h (Option.elim b y Subtype.val)) =
        (match b with | none => 1 - ε | some _ => ε / (Fintype.card (G.neighborSet y) : ℝ)) *
          h (Option.elim b y Subtype.val) := by
      intro b
      rw [← Finset.sum_mul, hmarg_y b]
    simp_rw [hinner, Fintype.sum_option]
    simp only [Option.elim_none, Option.elim_some]
    unfold graphLaplacian
    have hsub : (∑ w : G.neighborSet y, (h w.1 - h y)) =
        (∑ w : G.neighborSet y, h w.1) - (Fintype.card (G.neighborSet y) : ℝ) * h y := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [hsub, ← Finset.mul_sum]
    field_simp [ne_of_gt hDy_pos]
    ring
  have hexp_x :
      (∑ a : Option (G.neighborSet x), ∑ b : Option (G.neighborSet y),
        π a b * h (Option.elim a x Subtype.val)) =
      h x + ε * graphLaplacian G h x := by
    have hinner : ∀ a : Option (G.neighborSet x),
        (∑ b : Option (G.neighborSet y), π a b * h (Option.elim a x Subtype.val)) =
        (match a with | none => 1 - ε | some _ => ε / (Fintype.card (G.neighborSet x) : ℝ)) *
          h (Option.elim a x Subtype.val) := by
      intro a
      rw [← Finset.sum_mul, hmarg_x a]
    simp_rw [hinner, Fintype.sum_option]
    simp only [Option.elim_none, Option.elim_some]
    unfold graphLaplacian
    have hsub : (∑ z : G.neighborSet x, (h z.1 - h x)) =
        (∑ z : G.neighborSet x, h z.1) - (Fintype.card (G.neighborSet x) : ℝ) * h x := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [hsub, ← Finset.mul_sum]
    field_simp [ne_of_gt hDx_pos]
    ring
  have hsplit :
      (∑ a : Option (G.neighborSet x), ∑ b : Option (G.neighborSet y),
        π a b * (h (Option.elim b y Subtype.val) - h (Option.elim a x Subtype.val))) =
      (∑ a : Option (G.neighborSet x), ∑ b : Option (G.neighborSet y),
        π a b * h (Option.elim b y Subtype.val)) -
      (∑ a : Option (G.neighborSet x), ∑ b : Option (G.neighborSet y),
        π a b * h (Option.elim a x Subtype.val)) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
  rw [hsplit, hexp_y, hexp_x] at hdiff_le
  have hbound : 1 + ε * (graphLaplacian G h y - graphLaplacian G h x) ≤ 1 + δ * ε := by
    linarith
  have hfinal : ε * (graphLaplacian G h y - graphLaplacian G h x) ≤ ε * δ := by linarith
  have hle_δ : graphLaplacian G h y - graphLaplacian G h x ≤ δ :=
    le_of_mul_le_mul_left hfinal hε_pos
  dsimp only [δ] at hle_δ
  linarith

/-! ### Finiteness of balls and spheres -/

lemma ball_finite {V : Type} {G : SimpleGraph V} [∀ v : V, Fintype (G.neighborSet v)]
    (hconn : G.Connected) (o : V) (r : ℕ) :
    Set.Finite {x : V | G.dist o x ≤ r} := by
  induction r with
  | zero =>
    have heq : {x : V | G.dist o x ≤ 0} = {o} := by
      ext x
      simp only [Set.mem_ofPred_eq, Nat.le_zero, Set.mem_singleton_iff]
      exact (dist_eq_zero_iff_of_conn hconn).trans eq_comm
    rw [heq]
    exact Set.finite_singleton o
  | succ m ih =>
    have hsub : {x : V | G.dist o x ≤ m + 1} ⊆
        {x : V | G.dist o x ≤ m} ∪ ⋃ z ∈ {x : V | G.dist o x ≤ m}, G.neighborSet z := by
      intro x hx
      rw [Set.mem_ofPred_eq] at hx
      by_cases hm : G.dist o x ≤ m
      · exact Or.inl hm
      · have hdist : G.dist o x = m + 1 := by omega
        obtain ⟨z, hxz, hz⟩ := exists_parent_of_dist_pos hconn o (x := x) (by omega)
        refine Or.inr (Set.mem_biUnion (show G.dist o z ≤ m by omega) ?_)
        exact hxz.symm
    exact (ih.union (ih.biUnion (fun z _ => Set.toFinite (G.neighborSet z)))).subset hsub

lemma sphere_finite {V : Type} {G : SimpleGraph V} [∀ v : V, Fintype (G.neighborSet v)]
    (hconn : G.Connected) (o : V) (t : ℕ) :
    Set.Finite {x : V | G.dist o x = t} :=
  (ball_finite hconn o t).subset (fun _ hx => le_of_eq hx)

lemma real_ball_eq_nat_ball {V : Type} (G : SimpleGraph V) (o : V) {R : ℝ} (hR : 0 ≤ R) :
    {x : V | (G.dist o x : ℝ) ≤ R} = {x : V | G.dist o x ≤ ⌊R⌋₊} := by
  ext x
  simp only [Set.mem_ofPred_eq]
  exact (Nat.le_floor_iff hR).symm

/-! ### Parent-closed sets and lowered distance function `h_F` (Eq. 2.2) -/

/-- A subset `F ⊆ V` is closed under parents (with respect to center `o`). -/
@[expose] def IsParentClosed {V : Type} (G : SimpleGraph V) (o : V) (F : Set V) : Prop :=
  ∀ x ∈ F, ∀ z : V, G.Adj x z → G.dist o z + 1 = G.dist o x → z ∈ F

/-- Lowered distance function `h_F = f - 1_{V \ F}`. -/
@[expose] def loweredDist {V : Type} (G : SimpleGraph V) (o : V) (F : Set V) (x : V) : ℝ :=
  (G.dist o x : ℝ) - open Classical in if x ∈ F then 0 else 1

lemma loweredDist_of_mem {V : Type} {G : SimpleGraph V} {o : V} {F : Set V} {x : V} (hx : x ∈ F) :
    loweredDist G o F x = (G.dist o x : ℝ) := by
  unfold loweredDist
  classical
  simp [hx]

lemma loweredDist_of_not_mem {V : Type} {G : SimpleGraph V} {o : V} {F : Set V} {x : V} (hx : x ∉ F) :
    loweredDist G o F x = (G.dist o x : ℝ) - 1 := by
  unfold loweredDist
  classical
  simp [hx]

lemma loweredDist_one_lipschitz {V : Type} {G : SimpleGraph V} (hconn : G.Connected)
    (o : V) {F : Set V} (hF : IsParentClosed G o F) :
    ∀ u v : V, G.Adj u v → |loweredDist G o F u - loweredDist G o F v| ≤ 1 := by
  intro u v huv
  have hdiff := dist_adj_diff_le_one hconn o huv
  by_cases hu : u ∈ F <;> by_cases hv : v ∈ F
  · rw [loweredDist_of_mem hu, loweredDist_of_mem hv, abs_le]
    have h1 : (G.dist o u : ℝ) ≤ (G.dist o v : ℝ) + 1 := by exact_mod_cast hdiff.1
    have h2 : (G.dist o v : ℝ) ≤ (G.dist o u : ℝ) + 1 := by exact_mod_cast hdiff.2
    constructor <;> linarith
  · rw [loweredDist_of_mem hu, loweredDist_of_not_mem hv, abs_le]
    have hne : G.dist o v + 1 ≠ G.dist o u := fun h => hv (hF u hu v huv h)
    have h1 : G.dist o u ≤ G.dist o v := by omega
    have h2 : G.dist o v ≤ G.dist o u + 1 := hdiff.2
    have hr1 : (G.dist o u : ℝ) ≤ (G.dist o v : ℝ) := by exact_mod_cast h1
    have hr2 : (G.dist o v : ℝ) ≤ (G.dist o u : ℝ) + 1 := by exact_mod_cast h2
    constructor <;> linarith
  · rw [loweredDist_of_not_mem hu, loweredDist_of_mem hv, abs_le]
    have hne : G.dist o u + 1 ≠ G.dist o v := fun h => hu (hF v hv u huv.symm h)
    have h1 : G.dist o v ≤ G.dist o u := by omega
    have h2 : G.dist o u ≤ G.dist o v + 1 := hdiff.1
    have hr1 : (G.dist o v : ℝ) ≤ (G.dist o u : ℝ) := by exact_mod_cast h1
    have hr2 : (G.dist o u : ℝ) ≤ (G.dist o v : ℝ) + 1 := by exact_mod_cast h2
    constructor <;> linarith
  · rw [loweredDist_of_not_mem hu, loweredDist_of_not_mem hv, abs_le]
    have h1 : (G.dist o u : ℝ) ≤ (G.dist o v : ℝ) + 1 := by exact_mod_cast hdiff.1
    have h2 : (G.dist o v : ℝ) ≤ (G.dist o u : ℝ) + 1 := by exact_mod_cast hdiff.2
    constructor <;> linarith

/-- Parent count `a_x = #{z ~ x : dist o z + 1 = dist o x}`. -/
@[expose] def parentCount {V : Type} (G : SimpleGraph V) [∀ v : V, Fintype (G.neighborSet v)]
    (o : V) (x : V) : ℕ :=
  open Classical in (Finset.univ.filter (fun z : G.neighborSet x => G.dist o z.1 + 1 = G.dist o x)).card

/-- Child count inside `F`: `m_F(x) = #{z ~ x : dist o z = dist o x + 1 ∧ z ∈ F}`. -/
@[expose] def childCountIn {V : Type} (G : SimpleGraph V) [∀ v : V, Fintype (G.neighborSet v)]
    (o : V) (F : Set V) (x : V) : ℕ :=
  open Classical in (Finset.univ.filter (fun z : G.neighborSet x => G.dist o z.1 = G.dist o x + 1 ∧ z.1 ∈ F)).card

/-- Horizontal neighbor count outside `F`: `#{z ~ x : dist o z = dist o x ∧ z ∉ F}`. -/
@[expose] def horizCountOut {V : Type} (G : SimpleGraph V) [∀ v : V, Fintype (G.neighborSet v)]
    (o : V) (F : Set V) (x : V) : ℕ :=
  open Classical in (Finset.univ.filter (fun z : G.neighborSet x => G.dist o z.1 = G.dist o x ∧ z.1 ∉ F)).card

/-- **Equation (2.2) (`arXiv:2612.33406`)**: Exact formula for `D_x * L h_F(x)` at `x ∈ F`. -/
lemma mul_laplacian_loweredDist {V : Type} {G : SimpleGraph V}
    [∀ v : V, Fintype (G.neighborSet v)]
    (hconn : G.Connected) (o : V) {F : Set V} (hF : IsParentClosed G o F)
    {x : V} (hx : x ∈ F) :
    (∑ z : G.neighborSet x, (loweredDist G o F z.1 - loweredDist G o F x)) =
    (childCountIn G o F x : ℝ) - (parentCount G o x : ℝ) - (horizCountOut G o F x : ℝ) := by
  classical
  have hpt : ∀ z : G.neighborSet x,
      loweredDist G o F z.1 - loweredDist G o F x =
      (if G.dist o z.1 = G.dist o x + 1 ∧ z.1 ∈ F then (1 : ℝ) else 0) -
      (if G.dist o z.1 + 1 = G.dist o x then (1 : ℝ) else 0) -
      (if G.dist o z.1 = G.dist o x ∧ z.1 ∉ F then (1 : ℝ) else 0) := by
    intro z
    have hdiff := dist_adj_diff_le_one hconn o z.2
    rw [loweredDist_of_mem hx]
    have htri : G.dist o z.1 + 1 = G.dist o x ∨ G.dist o z.1 = G.dist o x ∨
        G.dist o z.1 = G.dist o x + 1 := by omega
    rcases htri with hpar | hhor | hchi
    · have hzF : z.1 ∈ F := hF x hx z.1 z.2 hpar
      rw [loweredDist_of_mem hzF]
      have hcast : (G.dist o z.1 : ℝ) + 1 = (G.dist o x : ℝ) := by exact_mod_cast hpar
      have hn1 : ¬ (G.dist o z.1 = G.dist o x + 1 ∧ z.1 ∈ F) := by omega
      have hn2 : ¬ (G.dist o z.1 = G.dist o x ∧ z.1 ∉ F) := by omega
      simp only [hpar, hn1, hn2, ↓reduceIte]
      linarith
    · by_cases hzF : z.1 ∈ F
      · rw [loweredDist_of_mem hzF]
        have hcast : (G.dist o z.1 : ℝ) = (G.dist o x : ℝ) := by exact_mod_cast hhor
        split_ifs <;> first | omega | (exfalso; tauto) | linarith
      · rw [loweredDist_of_not_mem hzF]
        have hcast : (G.dist o z.1 : ℝ) = (G.dist o x : ℝ) := by exact_mod_cast hhor
        split_ifs <;> first | omega | (exfalso; tauto) | linarith
    · by_cases hzF : z.1 ∈ F
      · rw [loweredDist_of_mem hzF]
        have hcast : (G.dist o z.1 : ℝ) = (G.dist o x : ℝ) + 1 := by exact_mod_cast hchi
        split_ifs <;> first | omega | (exfalso; tauto) | linarith
      · rw [loweredDist_of_not_mem hzF]
        have hcast : (G.dist o z.1 : ℝ) = (G.dist o x : ℝ) + 1 := by exact_mod_cast hchi
        split_ifs <;> first | omega | (exfalso; tauto) | linarith
  simp_rw [hpt, Finset.sum_sub_distrib]
  unfold childCountIn parentCount horizCountOut
  simp only [Finset.sum_boole]

lemma graphLaplacian_loweredDist {V : Type} {G : SimpleGraph V}
    [∀ v : V, Fintype (G.neighborSet v)]
    (hconn : G.Connected) (o : V) {F : Set V} (hF : IsParentClosed G o F)
    {x : V} (hx : x ∈ F) :
    graphLaplacian G (loweredDist G o F) x =
    ((childCountIn G o F x : ℝ) - (parentCount G o x : ℝ) - (horizCountOut G o F x : ℝ)) /
      (Fintype.card (G.neighborSet x) : ℝ) := by
  unfold graphLaplacian
  rw [mul_laplacian_loweredDist hconn o hF hx]

lemma graphLaplacian_ge_neg_one {V : Type} {G : SimpleGraph V}
    [∀ v : V, Fintype (G.neighborSet v)]
    (h : V → ℝ) (hlip : ∀ u v : V, G.Adj u v → |h u - h v| ≤ 1)
    {x : V} (hpos : 0 < Fintype.card (G.neighborSet x)) :
    -1 ≤ graphLaplacian G h x := by
  unfold graphLaplacian
  have hDpos : (0 : ℝ) < (Fintype.card (G.neighborSet x) : ℝ) := by exact_mod_cast hpos
  rw [le_div_iff₀ hDpos]
  have hsum : -((Fintype.card (G.neighborSet x) : ℝ)) ≤ ∑ z : G.neighborSet x, (h z.1 - h x) := by
    calc -((Fintype.card (G.neighborSet x) : ℝ))
        = ∑ _z : G.neighborSet x, (-1 : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
      _ ≤ ∑ z : G.neighborSet x, (h z.1 - h x) := by
            apply Finset.sum_le_sum; intro z _
            have := (abs_le.mp (hlip z.1 x z.2.symm)).1
            linarith
  linarith

lemma parentClosed_mem_root {V : Type} {G : SimpleGraph V} (hconn : G.Connected) (o : V)
    {F : Set V} (hF : IsParentClosed G o F) (hne : F.Nonempty) : o ∈ F := by
  obtain ⟨x, hx⟩ := hne
  suffices h : ∀ k : ℕ, ∀ y ∈ F, G.dist o y = k → o ∈ F from h (G.dist o x) x hx rfl
  intro k
  induction k with
  | zero =>
    intro y hy h0
    have hyo : y = o := ((dist_eq_zero_iff_of_conn hconn).mp h0).symm
    rwa [← hyo]
  | succ m ih =>
    intro y hy hm
    obtain ⟨z, hyz, hz⟩ := exists_parent_of_dist_pos hconn o (x := y) (by omega)
    exact ih z (hF y hy z hyz hz) (by omega)

end

end LLYCurvatureGrowth
