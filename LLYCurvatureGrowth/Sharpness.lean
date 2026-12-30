module

public import LLYCurvatureGrowth.OrderedTree

public section

namespace LLYCurvatureGrowth

noncomputable section

/-! ### Helper: `List.sum` equals finite sum of `getD` -/

lemma list_sum_eq_fin_sum (l : List ℕ) :
    l.sum = ∑ i : Fin l.length, l.getD i.1 0 := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.sum_cons, List.length_cons, Fin.sum_univ_succ]
    simp only [Fin.val_zero, List.getD_cons_zero, Fin.val_succ, List.getD_cons_succ]
    rw [ih]

lemma list_eq_of_getD_eq {l₁ l₂ : List ℕ} (hlen : l₁.length = l₂.length)
    (h : ∀ i : ℕ, i < l₁.length → l₁.getD i 0 = l₂.getD i 0) : l₁ = l₂ := by
  apply List.ext_getElem hlen
  intro i h1 h2
  have hg := h i h1
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1,
    List.getElem?_eq_getElem h2, Option.getD_some] at hg
  exact hg

/-! ### Even degree `d = 2k`: Integer lattice `ℤ^k` -/

/-- L1 distance on `ℤ^k`. -/
@[expose] def l1Dist {k : ℕ} (x y : Fin k → ℤ) : ℕ :=
  ∑ i : Fin k, (x i - y i).natAbs

lemma l1Dist_self {k : ℕ} (x : Fin k → ℤ) : l1Dist x x = 0 := by
  simp [l1Dist]

lemma l1Dist_comm {k : ℕ} (x y : Fin k → ℤ) : l1Dist x y = l1Dist y x := by
  unfold l1Dist
  apply Finset.sum_congr rfl; intro i _
  have h : x i - y i = -(y i - x i) := by ring
  rw [h, Int.natAbs_neg]

lemma l1Dist_triangle {k : ℕ} (x y z : Fin k → ℤ) :
    l1Dist x z ≤ l1Dist x y + l1Dist y z := by
  unfold l1Dist
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum; intro i _
  have h : x i - z i = (x i - y i) + (y i - z i) := by ring
  rw [h]
  exact Int.natAbs_add_le _ _

lemma l1Dist_eq_zero_iff {k : ℕ} {x y : Fin k → ℤ} : l1Dist x y = 0 ↔ x = y := by
  constructor
  · intro h
    funext i
    have hi : (x i - y i).natAbs = 0 :=
      (Finset.sum_eq_zero_iff.mp h) i (Finset.mem_univ i)
    have hsub : x i - y i = 0 := Int.natAbs_eq_zero.mp hi
    omega
  · rintro rfl; exact l1Dist_self x

/-- Nearest-neighbor lattice graph on `ℤ^k`. -/
@[expose] def latticeGraph (k : ℕ) : SimpleGraph (Fin k → ℤ) where
  Adj x y := l1Dist x y = 1
  symm := ⟨fun x y h => by rw [l1Dist_comm]; exact h⟩
  loopless := ⟨fun x h => by rw [l1Dist_self] at h; omega⟩

lemma lattice_step_l1 {k : ℕ} (x : Fin k → ℤ) (i : Fin k) (b : Bool) :
    l1Dist x (Function.update x i (if b then x i + 1 else x i - 1)) = 1 := by
  unfold l1Dist
  rw [Finset.sum_eq_single i]
  · cases b <;> simp
  · intro j _ hji; simp [hji]
  · intro hni; exact (hni (Finset.mem_univ i)).elim

lemma lattice_adj_iff_update {k : ℕ} {x y : Fin k → ℤ} :
    (latticeGraph k).Adj x y ↔
    ∃ (i : Fin k) (b : Bool), y = Function.update x i (if b then x i + 1 else x i - 1) := by
  constructor
  · intro hadj
    change l1Dist x y = 1 at hadj
    have hex : ∃ i : Fin k, (x i - y i).natAbs ≠ 0 := by
      by_contra hall
      push Not at hall
      have h0 : l1Dist x y = 0 := Finset.sum_eq_zero (fun i _ => hall i)
      omega
    obtain ⟨i, hi⟩ := hex
    have hsplit : l1Dist x y = (x i - y i).natAbs + ∑ j ∈ Finset.univ.erase i, (x j - y j).natAbs :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
    have hi1 : (x i - y i).natAbs = 1 := by omega
    have hrest : ∑ j ∈ Finset.univ.erase i, (x j - y j).natAbs = 0 := by omega
    have hother : ∀ j : Fin k, j ≠ i → y j = x j := by
      intro j hji
      have hj0 : (x j - y j).natAbs = 0 :=
        (Finset.sum_eq_zero_iff.mp hrest) j (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
      have := Int.natAbs_eq_zero.mp hj0
      omega
    have hcases : y i = x i + 1 ∨ y i = x i - 1 := by omega
    rcases hcases with hplus | hminus
    · refine ⟨i, true, funext fun j => ?_⟩
      by_cases hji : j = i
      · subst hji; simp [hplus]
      · simp [hji, hother j hji]
    · refine ⟨i, false, funext fun j => ?_⟩
      by_cases hji : j = i
      · subst hji; simp [hminus]
      · simp [hji, hother j hji]
  · rintro ⟨i, b, rfl⟩
    exact lattice_step_l1 x i b

/-- Bijection between neighbors of `x` in `ℤ^k` and `Fin k × Bool`. -/
@[expose] def latticeNeighborEquiv (k : ℕ) (x : Fin k → ℤ) :
    (Fin k × Bool) ≃ (latticeGraph k).neighborSet x :=
  open Classical in
  { toFun := fun p => ⟨Function.update x p.1 (if p.2 then x p.1 + 1 else x p.1 - 1),
      lattice_step_l1 x p.1 p.2⟩
    invFun := fun z =>
      let i := Classical.choose (lattice_adj_iff_update.mp z.2)
      let b := Classical.choose (Classical.choose_spec (lattice_adj_iff_update.mp z.2))
      (i, b)
    left_inv := fun ⟨i, b⟩ => by
      have hspec := Classical.choose_spec (lattice_adj_iff_update.mp (lattice_step_l1 x i b))
      set i' := Classical.choose (lattice_adj_iff_update.mp (lattice_step_l1 x i b))
      have hb' := Classical.choose_spec hspec
      set b' := Classical.choose hspec
      have hi_eq : i' = i := by
        by_contra hne
        have h1 := congrFun hb' i'
        simp only [Function.update_self, Function.update_of_ne hne] at h1
        revert h1; generalize b' = bv
        cases bv <;> intro h1 <;> simp only [↓reduceIte, Bool.false_eq_true] at h1 <;> omega
      have hb'2 : Function.update x i (if b then x i + 1 else x i - 1) =
          Function.update x i (if b' then x i + 1 else x i - 1) := by
        rw [hi_eq] at hb'; exact hb'
      have h1 := congrFun hb'2 i
      simp only [Function.update_self] at h1
      have hb_eq : b' = b := by
        revert h1; generalize b' = bv
        cases b <;> cases bv <;> intro h1 <;>
          simp only [↓reduceIte, Bool.false_eq_true] at h1 <;> first | rfl | omega
      exact Prod.ext hi_eq hb_eq
    right_inv := fun z => by
      apply Subtype.ext
      exact (Classical.choose_spec (Classical.choose_spec (lattice_adj_iff_update.mp z.2))).symm }

lemma lattice_exists_walk (k : ℕ) (x y : Fin k → ℤ) :
    ∃ p : (latticeGraph k).Walk x y, p.length = l1Dist x y := by
  suffices h : ∀ s : ℕ, ∀ x y : Fin k → ℤ, l1Dist x y = s →
      ∃ p : (latticeGraph k).Walk x y, p.length = s from h (l1Dist x y) x y rfl
  intro s
  induction s with
  | zero =>
    intro x y h0
    have hxy : x = y := l1Dist_eq_zero_iff.mp h0
    subst hxy
    exact ⟨SimpleGraph.Walk.nil, rfl⟩
  | succ m ih =>
    intro x y hm
    have hex : ∃ i : Fin k, x i ≠ y i := by
      by_contra hall
      push Not at hall
      have h0 : l1Dist x y = 0 := Finset.sum_eq_zero (fun i _ => by simp [hall i])
      omega
    obtain ⟨i, hi⟩ := hex
    let b : Bool := decide (x i < y i)
    let x' : Fin k → ℤ := Function.update x i (if b then x i + 1 else x i - 1)
    have hadj : (latticeGraph k).Adj x x' := lattice_step_l1 x i b
    have hdist' : l1Dist x' y = m := by
      have h1 : l1Dist x y = (x i - y i).natAbs + ∑ j ∈ Finset.univ.erase i, (x j - y j).natAbs :=
        (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
      have h2 : l1Dist x' y = (x' i - y i).natAbs + ∑ j ∈ Finset.univ.erase i, (x' j - y j).natAbs :=
        (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
      have her : ∑ j ∈ Finset.univ.erase i, (x' j - y j).natAbs =
          ∑ j ∈ Finset.univ.erase i, (x j - y j).natAbs := by
        apply Finset.sum_congr rfl; intro j hj
        simp [x', Finset.ne_of_mem_erase hj]
      have hstep : (x' i - y i).natAbs + 1 = (x i - y i).natAbs := by
        dsimp only [x', b]
        rw [Function.update_self]
        by_cases hlt : x i < y i
        · simp [hlt]; omega
        · simp [hlt]; omega
      omega
    obtain ⟨q, hq⟩ := ih x' y hdist'
    exact ⟨SimpleGraph.Walk.cons hadj q, by simp [hq]⟩

lemma lattice_l1_le_walk_length {k : ℕ} {x y : Fin k → ℤ} (p : (latticeGraph k).Walk x y) :
    l1Dist x y ≤ p.length := by
  induction p with
  | nil => simp [l1Dist_self]
  | @cons a b c hab q ih =>
    simp only [SimpleGraph.Walk.length_cons]
    have htri := l1Dist_triangle a b c
    change l1Dist a b = 1 at hab
    omega

lemma lattice_connected (k : ℕ) : (latticeGraph k).Connected := by
  refine ⟨fun x y => ?_⟩
  obtain ⟨p, _⟩ := lattice_exists_walk k x y
  exact ⟨p⟩

lemma lattice_dist_eq (k : ℕ) (x y : Fin k → ℤ) :
    (latticeGraph k).dist x y = l1Dist x y := by
  obtain ⟨p, hp⟩ := lattice_exists_walk k x y
  have hle : (latticeGraph k).dist x y ≤ l1Dist x y := hp ▸ (latticeGraph k).dist_le p
  obtain ⟨q, hq⟩ := ((lattice_connected k) x y).exists_walk_length_eq_dist
  have hge : l1Dist x y ≤ (latticeGraph k).dist x y := hq ▸ lattice_l1_le_walk_length q
  omega

/-- Generic translation coupling lemma: if every edge `x ~ y` admits a neighbor bijection
`shift : N(x) ≃ N(y)` with `dist z (shift z) ≤ 1`, then `G` has nonnegative LLY curvature! -/
lemma nonnegLLY_of_translation_bijection {V : Type} (G : SimpleGraph V)
    [∀ v : V, Fintype (G.neighborSet v)] (hconn : G.Connected)
    (hshift : ∀ {x y : V}, G.Adj x y →
      ∃ e : G.neighborSet x ≃ G.neighborSet y,
        ∀ z : G.neighborSet x, G.dist z.1 (e z).1 ≤ 1) :
    HasNonnegLLY G := by
  intro x y hxy δ hδ
  obtain ⟨e, he⟩ := hshift hxy
  have hcard_eq : Fintype.card (G.neighborSet x) = Fintype.card (G.neighborSet y) :=
    Fintype.card_congr e
  have hDx_pos : (0 : ℝ) < (Fintype.card (G.neighborSet x) : ℝ) := by
    exact_mod_cast card_neighborSet_pos_of_adj hxy
  refine ⟨1, zero_lt_one, fun ε hε0 hε1 => ?_⟩
  classical
  let π : Option (G.neighborSet x) → Option (G.neighborSet y) → ℝ := fun a b =>
    match a, b with
    | none, none => 1 - ε
    | some z, some w => if w = e z then ε / (Fintype.card (G.neighborSet x) : ℝ) else 0
    | _, _ => 0
  refine ⟨π, ?_, ?_, ?_, ?_⟩
  · intro a b
    cases a <;> cases b
    · dsimp only [π]; linarith
    · exact le_refl 0
    · exact le_refl 0
    · dsimp only [π]; split_ifs <;> positivity
  · intro a
    cases a with
    | none =>
      rw [Fintype.sum_option]
      simp [π]
    | some z =>
      rw [Fintype.sum_option]
      simp [π]
  · intro b
    cases b with
    | none =>
      rw [Fintype.sum_option]
      simp [π]
    | some w =>
      rw [Fintype.sum_option]
      simp only [π, zero_add, hcard_eq]
      rw [Finset.sum_eq_single (e.symm w)]
      · simp
      · intro z _ hz
        have hne : w ≠ e z := fun h => hz (by rw [h, e.symm_apply_apply])
        simp [hne]
      · intro hni; exact (hni (Finset.mem_univ _)).elim
  · rw [Fintype.sum_option]
    have hnone :
        (∑ b : Option (G.neighborSet y),
          π none b * (G.dist (Option.elim (none : Option (G.neighborSet x)) x Subtype.val) (Option.elim b y Subtype.val) : ℝ)) =
        (1 - ε) * 1 := by
      rw [Fintype.sum_option]
      simp only [π, zero_mul, Finset.sum_const_zero, add_zero, Option.elim_none,
        dist_of_adj hconn hxy, Nat.cast_one]
    have hsome :
        (∑ z : G.neighborSet x, ∑ b : Option (G.neighborSet y),
          π (some z) b * (G.dist (Option.elim (some z) x Subtype.val) (Option.elim b y Subtype.val) : ℝ)) ≤
        ε := by
      have hterm : ∀ z : G.neighborSet x,
          (∑ b : Option (G.neighborSet y),
            π (some z) b * (G.dist (Option.elim (some z) x Subtype.val) (Option.elim b y Subtype.val) : ℝ)) ≤
          ε / (Fintype.card (G.neighborSet x) : ℝ) := by
        intro z
        rw [Fintype.sum_option]
        simp only [π, zero_mul, zero_add, Option.elim_some]
        rw [Finset.sum_eq_single (e z)]
        · simp only [↓reduceIte]
          have hd1 : (G.dist z.1 (e z).1 : ℝ) ≤ 1 := by exact_mod_cast he z
          have hnn : 0 ≤ ε / (Fintype.card (G.neighborSet x) : ℝ) := by positivity
          nlinarith
        · intro w _ hw; simp [hw]
        · intro hni; exact (hni (Finset.mem_univ _)).elim
      calc (∑ z : G.neighborSet x, ∑ b : Option (G.neighborSet y),
              π (some z) b * (G.dist (Option.elim (some z) x Subtype.val) (Option.elim b y Subtype.val) : ℝ))
          ≤ ∑ _z : G.neighborSet x, ε / (Fintype.card (G.neighborSet x) : ℝ) :=
            Finset.sum_le_sum (fun z _ => hterm z)
        _ = ε := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel₀ _ (ne_of_gt hDx_pos)]
    rw [hnone]
    have : 0 < δ * ε := mul_pos hδ hε0
    linarith

lemma lattice_growth_lower (k : ℕ) (hk : 1 ≤ k) (t : ℕ) :
    (t + k - 1).choose (k - 1) ≤ Set.ncard {x : Fin k → ℤ | l1Dist (fun _ => 0) x = t} ∧
    (t + k).choose k ≤ Set.ncard {x : Fin k → ℤ | l1Dist (fun _ => 0) x ≤ t} := by
  let _ : ∀ v : Fin k → ℤ, Fintype ((latticeGraph k).neighborSet v) :=
    fun v => Fintype.ofEquiv (Fin k × Bool) (latticeNeighborEquiv k v)
  have hfin_s : Set.Finite {x : Fin k → ℤ | l1Dist (fun _ => 0) x = t} := by
    have h := sphere_finite (lattice_connected k) (fun _ => 0) t
    simpa only [lattice_dist_eq] using h
  have hfin_b : Set.Finite {x : Fin k → ℤ | l1Dist (fun _ => 0) x ≤ t} := by
    have h := ball_finite (lattice_connected k) (fun _ => 0) t
    simpa only [lattice_dist_eq] using h
  constructor
  · -- Sphere lower bound via `rankLists (k - 1) t`.
    have hcard_r : (rankLists (k - 1) t).card = (t + k - 1).choose (k - 1) := by
      rw [card_rankLists]
      have h1 : k - 1 + t = t + k - 1 := by omega
      rw [h1]
      have hsym := Nat.choose_symm (show t ≤ t + k - 1 by omega)
      have h2 : t + k - 1 - t = k - 1 := by omega
      rw [h2] at hsym
      exact hsym.symm
    rw [← hcard_r, Set.ncard_eq_toFinset_card _ hfin_s]
    let φ : List ℕ → (Fin k → ℤ) := fun l i =>
      if (i : ℕ) = 0 then ((t - l.sum : ℕ) : ℤ) else ((l.getD (i.1 - 1) 0 : ℕ) : ℤ)
    refine Finset.card_le_card_of_injOn φ ?_ ?_
    · intro l hl
      rw [Finset.mem_coe, mem_rankLists_iff] at hl
      rw [Finset.mem_coe, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
      unfold l1Dist
      have hk_eq : k = (k - 1) + 1 := by omega
      let i0 : Fin k := ⟨0, by omega⟩
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
      have h0 : (0 - φ l i0).natAbs = t - l.sum := by
        simp [φ, i0]
      have hrest : (∑ i ∈ Finset.univ.erase i0, (0 - φ l i).natAbs) = l.sum := by
        have hsum_l := list_sum_eq_fin_sum l
        rw [hsum_l]
        refine Finset.sum_bij (fun i hi => ⟨i.1 - 1, by
            have hne : i ≠ i0 := Finset.ne_of_mem_erase hi
            have hne0 : (i : ℕ) ≠ 0 := fun h => hne (Fin.ext h)
            omega⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun a ha b hb hab => by
            have hna : (a : ℕ) ≠ 0 := fun h => Finset.ne_of_mem_erase ha (Fin.ext h)
            have hnb : (b : ℕ) ≠ 0 := fun h => Finset.ne_of_mem_erase hb (Fin.ext h)
            have hv : a.1 - 1 = b.1 - 1 := congrArg Fin.val hab
            exact Fin.ext (by omega))
          (fun j _ => ⟨⟨j.1 + 1, by omega⟩,
            Finset.mem_erase.mpr ⟨fun h => by have := congrArg Fin.val h; simp [i0] at this,
              Finset.mem_univ _⟩,
            Fin.ext (by simp)⟩)
          (fun i hi => by
            have hne0 : (i : ℕ) ≠ 0 := fun h => Finset.ne_of_mem_erase hi (Fin.ext h)
            simp [φ, hne0])
      rw [h0, hrest]
      omega
    · intro l₁ hl₁ l₂ hl₂ heq
      rw [Finset.mem_coe, mem_rankLists_iff] at hl₁ hl₂
      apply list_eq_of_getD_eq (by omega)
      intro j hj
      have hj' : j + 1 < k := by omega
      have hval := congrFun heq ⟨j + 1, hj'⟩
      dsimp only [φ] at hval
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel] at hval
      exact_mod_cast hval
  · -- Ball lower bound via `rankLists k t`.
    have hcard_r : (rankLists k t).card = (t + k).choose k := by
      rw [card_rankLists, add_comm]
      have hsym := Nat.choose_symm (show t ≤ t + k by omega)
      have h2 : t + k - t = k := by omega
      rw [h2] at hsym
      exact hsym.symm
    rw [← hcard_r, Set.ncard_eq_toFinset_card _ hfin_b]
    let ψ : List ℕ → (Fin k → ℤ) := fun l i => ((l.getD i.1 0 : ℕ) : ℤ)
    refine Finset.card_le_card_of_injOn ψ ?_ ?_
    · intro l hl
      rw [Finset.mem_coe, mem_rankLists_iff] at hl
      rw [Finset.mem_coe, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
      unfold l1Dist
      have hsum : (∑ i : Fin k, (0 - ψ l i).natAbs) = l.sum := by
        rw [list_sum_eq_fin_sum l]
        refine Finset.sum_bij (fun i _ => ⟨i.1, by omega⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun a _ b _ hab => Fin.ext (by simpa using congrArg Fin.val hab))
          (fun j _ => ⟨⟨j.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          (fun i _ => by simp [ψ])
      rw [hsum]
      exact hl.2
    · intro l₁ hl₁ l₂ hl₂ heq
      rw [Finset.mem_coe, mem_rankLists_iff] at hl₁ hl₂
      apply list_eq_of_getD_eq (by omega)
      intro j hj
      have hval := congrFun heq ⟨j, by omega⟩
      dsimp only [ψ] at hval
      exact_mod_cast hval

/-! ### Odd degree `d = 2k + 1`: Cartesian product `ℤ^k □ K_2` -/

/-- L1 distance on `ℤ^k × Bool`. -/
@[expose] def prodDist {k : ℕ} (p q : (Fin k → ℤ) × Bool) : ℕ :=
  l1Dist p.1 q.1 + if p.2 = q.2 then 0 else 1

lemma prodDist_self {k : ℕ} (p : (Fin k → ℤ) × Bool) : prodDist p p = 0 := by
  simp [prodDist, l1Dist_self]

lemma prodDist_comm {k : ℕ} (p q : (Fin k → ℤ) × Bool) : prodDist p q = prodDist q p := by
  unfold prodDist
  rw [l1Dist_comm]
  by_cases h : p.2 = q.2
  · simp [h]
  · have h' : q.2 ≠ p.2 := Ne.symm h
    simp [h, h']

lemma prodDist_triangle {k : ℕ} (p q r : (Fin k → ℤ) × Bool) :
    prodDist p r ≤ prodDist p q + prodDist q r := by
  unfold prodDist
  have h1 := l1Dist_triangle p.1 q.1 r.1
  cases p.2 <;> cases q.2 <;> cases r.2 <;> simp <;> omega

/-- Cartesian product graph `ℤ^k □ K_2`. -/
@[expose] def prodGraph (k : ℕ) : SimpleGraph ((Fin k → ℤ) × Bool) where
  Adj p q := prodDist p q = 1
  symm := ⟨fun p q h => by rw [prodDist_comm]; exact h⟩
  loopless := ⟨fun p h => by rw [prodDist_self] at h; omega⟩

@[expose] def prodNeighborEquiv (k : ℕ) (p : (Fin k → ℤ) × Bool) :
    Option (Fin k × Bool) ≃ (prodGraph k).neighborSet p :=
  open Classical in
  { toFun := fun opt =>
      match opt with
      | none => ⟨(p.1, !p.2), by
          change prodDist p (p.1, !p.2) = 1
          unfold prodDist; rw [l1Dist_self]; cases p.2 <;> simp⟩
      | some q =>
          let z := latticeNeighborEquiv k p.1 q
          ⟨(z.1, p.2), by
            change prodDist p (z.1, p.2) = 1
            unfold prodDist; have hz : l1Dist p.1 z.1 = 1 := z.2; simp [hz]⟩
    invFun := fun w =>
      if h : w.1.2 = p.2 then
        some ((latticeNeighborEquiv k p.1).symm ⟨w.1.1, by
          have hw : prodDist p w.1 = 1 := w.2
          unfold prodDist at hw
          simp [h.symm] at hw
          exact hw⟩)
      else none
    left_inv := fun opt => by
      cases opt with
      | none => simp
      | some q => simp
    right_inv := fun w => by
      apply Subtype.ext
      by_cases h : w.1.2 = p.2
      · simp only [h, ↓reduceDIte]
        apply Prod.ext
        · exact congrArg Subtype.val ((latticeNeighborEquiv k p.1).apply_symm_apply _)
        · exact h.symm
      · simp only [h, ↓reduceDIte]
        have hw : prodDist p w.1 = 1 := w.2
        unfold prodDist at hw
        have hne : p.2 ≠ w.1.2 := Ne.symm h
        simp only [hne, ↓reduceIte] at hw
        have h1 : l1Dist p.1 w.1.1 = 0 := by omega
        apply Prod.ext
        · exact l1Dist_eq_zero_iff.mp h1
        · cases hp : p.2 <;> cases hw2 : w.1.2 <;> simp_all }

lemma prod_exists_walk (k : ℕ) (p q : (Fin k → ℤ) × Bool) :
    ∃ w : (prodGraph k).Walk p q, w.length = prodDist p q := by
  obtain ⟨wl, hwl⟩ := lattice_exists_walk k p.1 q.1
  -- Lift `wl` to the slice `b = p.2`.
  have hlift : ∀ {a b : Fin k → ℤ} (c : Bool) (w : (latticeGraph k).Walk a b),
      ∃ w' : (prodGraph k).Walk (a, c) (b, c), w'.length = w.length := by
    intro a b c w
    induction w with
    | nil => exact ⟨SimpleGraph.Walk.nil, rfl⟩
    | @cons u v z huv r ih =>
      obtain ⟨r', hr'⟩ := ih
      have hadj : (prodGraph k).Adj (u, c) (v, c) := by
        change prodDist (u, c) (v, c) = 1
        unfold prodDist; change l1Dist u v = 1 at huv; simp [huv]
      exact ⟨SimpleGraph.Walk.cons hadj r', by simp [hr']⟩
  obtain ⟨w1, hw1⟩ := hlift p.2 wl
  by_cases hbc : p.2 = q.2
  · rcases q with ⟨q1, q2⟩
    dsimp only at hbc w1 hw1 hwl ⊢
    subst hbc
    refine ⟨w1, ?_⟩
    unfold prodDist
    simp [hw1, hwl]
  · have hstep : (prodGraph k).Adj (q.1, p.2) q := by
      change prodDist (q.1, p.2) q = 1
      unfold prodDist; rw [l1Dist_self]; simp [hbc]
    refine ⟨w1.append (SimpleGraph.Walk.cons hstep SimpleGraph.Walk.nil), ?_⟩
    unfold prodDist
    simp [hw1, hwl, hbc]

lemma prod_dist_le_walk_length {k : ℕ} {p q : (Fin k → ℤ) × Bool} (w : (prodGraph k).Walk p q) :
    prodDist p q ≤ w.length := by
  induction w with
  | nil => simp [prodDist_self]
  | @cons a b c hab r ih =>
    simp only [SimpleGraph.Walk.length_cons]
    have htri := prodDist_triangle a b c
    change prodDist a b = 1 at hab
    omega

lemma prod_connected (k : ℕ) : (prodGraph k).Connected := by
  refine ⟨fun p q => ?_⟩
  obtain ⟨w, _⟩ := prod_exists_walk k p q
  exact ⟨w⟩

lemma prod_dist_eq (k : ℕ) (p q : (Fin k → ℤ) × Bool) :
    (prodGraph k).dist p q = prodDist p q := by
  obtain ⟨w, hw⟩ := prod_exists_walk k p q
  have hle : (prodGraph k).dist p q ≤ prodDist p q := hw ▸ (prodGraph k).dist_le w
  obtain ⟨r, hr⟩ := ((prod_connected k) p q).exists_walk_length_eq_dist
  have hge : prodDist p q ≤ (prodGraph k).dist p q := hr ▸ prod_dist_le_walk_length r
  omega

/-- **Theorem 1.1 (`arXiv:2612.33406`, sharpness for all `d ≥ 2`)**. -/
theorem lly_sharpness_even_and_odd_proof (d : ℕ) (hd : 2 ≤ d) :
    ∃ (V : Type) (G : SimpleGraph V) (_ : ∀ v : V, Fintype (G.neighborSet v)),
      G.Connected ∧
      (∀ v : V, Fintype.card (G.neighborSet v) = d) ∧
      (∃ col : V → Bool, ∀ x y : V, G.Adj x y → col x ≠ col y) ∧
      HasNonnegLLY G ∧
      ∃ o : V, ∀ t : ℕ,
        Set.Finite {x : V | G.dist o x = t} ∧
        Set.Finite {x : V | G.dist o x ≤ t} ∧
        (t + d / 2 - 1).choose (d / 2 - 1) ≤ Set.ncard {x : V | G.dist o x = t} ∧
        (t + d / 2).choose (d / 2) ≤ Set.ncard {x : V | G.dist o x ≤ t} := by
  set k : ℕ := d / 2
  have hk1 : 1 ≤ k := by omega
  by_cases heven : d % 2 = 0
  · -- Even degree `d = 2k`: `ℤ^k`.
    have hd_eq : 2 * k = d := by omega
    let instF : ∀ v : Fin k → ℤ, Fintype ((latticeGraph k).neighborSet v) :=
      fun v => Fintype.ofEquiv (Fin k × Bool) (latticeNeighborEquiv k v)
    refine ⟨Fin k → ℤ, latticeGraph k, instF, lattice_connected k, ?_, ?_, ?_, fun _ => 0, ?_⟩
    · intro v
      have := Fintype.card_congr (latticeNeighborEquiv k v)
      simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at this
      omega
    · refine ⟨fun x => decide ((∑ i : Fin k, x i) % 2 = 0), fun x y hxy => ?_⟩
      obtain ⟨i, b, rfl⟩ := lattice_adj_iff_update.mp hxy
      have hsum : (∑ j : Fin k, Function.update x i (if b then x i + 1 else x i - 1) j) =
          (∑ j : Fin k, x j) + (if b then 1 else -1) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
            ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        have her : ∑ j ∈ Finset.univ.erase i,
            Function.update x i (if b then x i + 1 else x i - 1) j =
            ∑ j ∈ Finset.univ.erase i, x j := by
          apply Finset.sum_congr rfl; intro j hj; simp [Finset.ne_of_mem_erase hj]
        rw [her, Function.update_self]
        cases b <;> simp <;> ring
      dsimp only
      rw [hsum]
      cases b <;> simp only [↓reduceIte, Bool.false_eq_true]
      · intro heq; have := congrArg (fun bb => bb = true) heq; simp at this; omega
      · intro heq; have := congrArg (fun bb => bb = true) heq; simp at this; omega
    · refine nonnegLLY_of_translation_bijection (latticeGraph k) (lattice_connected k) ?_
      intro x y hxy
      refine ⟨{
        toFun := fun z => ⟨fun i => z.1 i + (y i - x i), by
          change l1Dist y (fun i => z.1 i + (y i - x i)) = 1
          have hz : l1Dist x z.1 = 1 := z.2
          rw [← hz]; unfold l1Dist; apply Finset.sum_congr rfl; intro i _
          have : y i - (z.1 i + (y i - x i)) = x i - z.1 i := by ring
          rw [this]⟩
        invFun := fun w => ⟨fun i => w.1 i + (x i - y i), by
          change l1Dist x (fun i => w.1 i + (x i - y i)) = 1
          have hw : l1Dist y w.1 = 1 := w.2
          rw [← hw]; unfold l1Dist; apply Finset.sum_congr rfl; intro i _
          have : x i - (w.1 i + (x i - y i)) = y i - w.1 i := by ring
          rw [this]⟩
        left_inv := fun z => Subtype.ext (funext fun i => by ring)
        right_inv := fun w => Subtype.ext (funext fun i => by ring)
      }, fun z => ?_⟩
      rw [lattice_dist_eq]
      change l1Dist z.1 (fun i => z.1 i + (y i - x i)) ≤ 1
      have h1 : l1Dist z.1 (fun i => z.1 i + (y i - x i)) = l1Dist x y := by
        unfold l1Dist; apply Finset.sum_congr rfl; intro i _
        have : z.1 i - (z.1 i + (y i - x i)) = x i - y i := by ring
        rw [this]
      rw [h1]
      change l1Dist x y = 1 at hxy
      omega
    · intro t
      have hlo := lattice_growth_lower k hk1 t
      refine ⟨sphere_finite (lattice_connected k) (fun _ => 0) t,
        ball_finite (lattice_connected k) (fun _ => 0) t, ?_, ?_⟩
      · simpa only [lattice_dist_eq] using hlo.1
      · simpa only [lattice_dist_eq] using hlo.2
  · -- Odd degree `d = 2k + 1`: `ℤ^k □ K_2`.
    have hd_eq : 2 * k + 1 = d := by omega
    let instF : ∀ v : (Fin k → ℤ) × Bool, Fintype ((prodGraph k).neighborSet v) :=
      fun v => Fintype.ofEquiv (Option (Fin k × Bool)) (prodNeighborEquiv k v)
    refine ⟨(Fin k → ℤ) × Bool, prodGraph k, instF, prod_connected k, ?_, ?_, ?_, (fun _ => 0, false), ?_⟩
    · intro v
      have := Fintype.card_congr (prodNeighborEquiv k v)
      simp only [Fintype.card_option, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at this
      omega
    · refine ⟨fun p => bne (decide ((∑ i : Fin k, p.1 i) % 2 = 0)) p.2, fun p q hpq => ?_⟩
      change prodDist p q = 1 at hpq
      unfold prodDist at hpq
      by_cases hbc : p.2 = q.2
      · simp only [hbc, ↓reduceIte, add_zero] at hpq
        obtain ⟨i, b, hq1⟩ := lattice_adj_iff_update.mp hpq
        have hsum : (∑ j : Fin k, q.1 j) = (∑ j : Fin k, p.1 j) + (if b then 1 else -1) := by
          rw [hq1, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
              ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
          have her : ∑ j ∈ Finset.univ.erase i,
              Function.update p.1 i (if b then p.1 i + 1 else p.1 i - 1) j =
              ∑ j ∈ Finset.univ.erase i, p.1 j := by
            apply Finset.sum_congr rfl; intro j hj; simp [Finset.ne_of_mem_erase hj]
          rw [her, Function.update_self]
          cases b <;> simp <;> ring
        dsimp only
        rw [hsum, ← hbc]
        cases b <;> cases hp2 : p.2 <;> simp only [↓reduceIte, Bool.false_eq_true]
        · intro heq; have := congrArg (fun bb => bb = true) heq; simp at this; omega
        · intro heq; have := congrArg (fun bb => bb = true) heq; simp at this; omega
        · intro heq; have := congrArg (fun bb => bb = true) heq; simp at this; omega
        · intro heq; have := congrArg (fun bb => bb = true) heq; simp at this; omega
      · simp only [hbc, ↓reduceIte] at hpq
        have h0 : l1Dist p.1 q.1 = 0 := by omega
        have hpq1 : p.1 = q.1 := l1Dist_eq_zero_iff.mp h0
        dsimp only
        rw [hpq1]
        cases hp2 : p.2 <;> cases hq2 : q.2 <;> simp_all
    · refine nonnegLLY_of_translation_bijection (prodGraph k) (prod_connected k) ?_
      intro x y hxy
      let Δb : Bool := bne x.2 y.2
      have hbne_inv : ∀ c : Bool, bne (bne c Δb) Δb = c := by
        intro c; cases c <;> cases Δb <;> rfl
      have hbne_eq : ∀ a b : Bool, (bne a Δb = bne b Δb) ↔ a = b := by
        intro a b; cases a <;> cases b <;> cases Δb <;> decide
      have hbne_y : bne x.2 Δb = y.2 := by
        dsimp only [Δb]; generalize x.2 = bx; generalize y.2 = by_; cases bx <;> cases by_ <;> rfl
      have hbne_x : bne y.2 Δb = x.2 := by
        dsimp only [Δb]; generalize x.2 = bx; generalize y.2 = by_; cases bx <;> cases by_ <;> rfl
      refine ⟨{
        toFun := fun z => ⟨(fun i => z.1.1 i + (y.1 i - x.1 i), bne z.1.2 Δb), by
          change prodDist y (fun i => z.1.1 i + (y.1 i - x.1 i), bne z.1.2 Δb) = 1
          have hz : prodDist x z.1 = 1 := z.2
          rw [← hz]; unfold prodDist
          congr 1
          · unfold l1Dist; apply Finset.sum_congr rfl; intro i _
            have : y.1 i - (z.1.1 i + (y.1 i - x.1 i)) = x.1 i - z.1.1 i := by ring
            rw [this]
          · have hiff : (y.2 = bne z.1.2 Δb) ↔ (x.2 = z.1.2) := by
              rw [← hbne_y, hbne_eq]
            simp only [hiff]⟩
        invFun := fun w => ⟨(fun i => w.1.1 i + (x.1 i - y.1 i), bne w.1.2 Δb), by
          change prodDist x (fun i => w.1.1 i + (x.1 i - y.1 i), bne w.1.2 Δb) = 1
          have hw : prodDist y w.1 = 1 := w.2
          rw [← hw]; unfold prodDist
          congr 1
          · unfold l1Dist; apply Finset.sum_congr rfl; intro i _
            have : x.1 i - (w.1.1 i + (x.1 i - y.1 i)) = y.1 i - w.1.1 i := by ring
            rw [this]
          · have hiff : (x.2 = bne w.1.2 Δb) ↔ (y.2 = w.1.2) := by
              rw [← hbne_x, hbne_eq]
            simp only [hiff]⟩
        left_inv := fun z => Subtype.ext (Prod.ext (funext fun i => by ring) (hbne_inv z.1.2))
        right_inv := fun w => Subtype.ext (Prod.ext (funext fun i => by ring) (hbne_inv w.1.2))
      }, fun z => ?_⟩
      rw [prod_dist_eq]
      change prodDist z.1 (fun i => z.1.1 i + (y.1 i - x.1 i), bne z.1.2 Δb) ≤ 1
      have h1 : prodDist z.1 (fun i => z.1.1 i + (y.1 i - x.1 i), bne z.1.2 Δb) = prodDist x y := by
        unfold prodDist
        congr 1
        · unfold l1Dist; apply Finset.sum_congr rfl; intro i _
          have : z.1.1 i - (z.1.1 i + (y.1 i - x.1 i)) = x.1 i - y.1 i := by ring
          rw [this]
        · have hiff : (z.1.2 = bne z.1.2 Δb) ↔ (x.2 = y.2) := by
            dsimp only [Δb]; generalize z.1.2 = bz; generalize x.2 = bx; generalize y.2 = by_
            cases bz <;> cases bx <;> cases by_ <;> decide
          simp only [hiff]
      rw [h1]
      change prodDist x y = 1 at hxy
      omega
    · intro t
      have hlo := lattice_growth_lower k hk1 t
      have hfin_s := sphere_finite (prod_connected k) (fun _ => 0, false) t
      have hfin_b := ball_finite (prod_connected k) (fun _ => 0, false) t
      refine ⟨hfin_s, hfin_b, ?_, ?_⟩
      · -- Inject `{x | l1Dist 0 x = t}` into `{p | prodGraph.dist (0, false) p = t}` via `x ↦ (x, false)`.
        have hfin_l : Set.Finite {x : Fin k → ℤ | l1Dist (fun _ => 0) x = t} := by
          let _ : ∀ v : Fin k → ℤ, Fintype ((latticeGraph k).neighborSet v) :=
            fun v => Fintype.ofEquiv (Fin k × Bool) (latticeNeighborEquiv k v)
          have h := sphere_finite (lattice_connected k) (fun _ => 0) t
          simpa only [lattice_dist_eq] using h
        refine le_trans hlo.1 ?_
        rw [Set.ncard_eq_toFinset_card _ hfin_l, Set.ncard_eq_toFinset_card _ hfin_s]
        refine Finset.card_le_card_of_injOn (fun x => (x, false)) ?_ ?_
        · intro x hx
          rw [Finset.mem_coe, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hx ⊢
          rw [prod_dist_eq]; unfold prodDist; simpa using hx
        · intro x _ y _ h; exact (Prod.mk.inj h).1
      · have hfin_l : Set.Finite {x : Fin k → ℤ | l1Dist (fun _ => 0) x ≤ t} := by
          let _ : ∀ v : Fin k → ℤ, Fintype ((latticeGraph k).neighborSet v) :=
            fun v => Fintype.ofEquiv (Fin k × Bool) (latticeNeighborEquiv k v)
          have h := ball_finite (lattice_connected k) (fun _ => 0) t
          simpa only [lattice_dist_eq] using h
        refine le_trans hlo.2 ?_
        rw [Set.ncard_eq_toFinset_card _ hfin_l, Set.ncard_eq_toFinset_card _ hfin_b]
        refine Finset.card_le_card_of_injOn (fun x => (x, false)) ?_ ?_
        · intro x hx
          rw [Finset.mem_coe, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hx ⊢
          rw [prod_dist_eq]; unfold prodDist; simpa using hx
        · intro x _ y _ h; exact (Prod.mk.inj h).1

end

end LLYCurvatureGrowth
