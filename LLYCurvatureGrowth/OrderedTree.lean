module

public import LLYCurvatureGrowth.Laplacian
public import Mathlib.Data.Nat.Choose.Sum

public section

namespace LLYCurvatureGrowth

noncomputable section

/-! ### Prefix-excluding lexicographic comparison `lexDiffLT` -/

/-- `lexDiffLT l₁ l₂` holds iff `l₁` and `l₂` differ at some index where both are defined, and
at the first such index `l₁` has a strictly smaller element. Automatically excludes prefix pairs! -/
@[expose] def lexDiffLT {α : Type} [LinearOrder α] : List α → List α → Prop
  | [], _ => False
  | _, [] => False
  | a :: as, b :: bs => a < b ∨ (a = b ∧ lexDiffLT as bs)

lemma lexDiffLT_irrefl {α : Type} [LinearOrder α] (l : List α) : ¬ lexDiffLT l l := by
  induction l with
  | nil => simp [lexDiffLT]
  | cons a as ih =>
    simp only [lexDiffLT, lt_self_iff_false, false_or, true_and]
    exact ih

lemma lexDiffLT_trans {α : Type} [LinearOrder α] {l₁ l₂ l₃ : List α}
    (h12 : lexDiffLT l₁ l₂) (h23 : lexDiffLT l₂ l₃) : lexDiffLT l₁ l₃ := by
  induction l₁ generalizing l₂ l₃ with
  | nil => exact h12.elim
  | cons a as ih =>
    cases l₂ with
    | nil => exact h12.elim
    | cons b bs =>
      cases l₃ with
      | nil => exact h23.elim
      | cons c cs =>
        unfold lexDiffLT at h12 h23 ⊢
        rcases h12 with hab | ⟨rfl, h12'⟩
        · rcases h23 with hbc | ⟨rfl, _⟩
          · exact Or.inl (lt_trans hab hbc)
          · exact Or.inl hab
        · rcases h23 with hbc | ⟨rfl, h23'⟩
          · exact Or.inl hbc
          · exact Or.inr ⟨rfl, ih h12' h23'⟩

lemma lexDiffLT_append_left {α : Type} [LinearOrder α] {l₁ l₂ : List α} (t : List α)
    (h : lexDiffLT l₁ l₂) : lexDiffLT (l₁ ++ t) l₂ := by
  induction l₁ generalizing l₂ with
  | nil => exact h.elim
  | cons a as ih =>
    cases l₂ with
    | nil => exact h.elim
    | cons b bs =>
      unfold lexDiffLT at h ⊢
      rcases h with hab | ⟨rfl, h'⟩
      · exact Or.inl hab
      · exact Or.inr ⟨rfl, ih h'⟩

lemma lexDiffLT_append_right {α : Type} [LinearOrder α] {l₁ l₂ : List α} (t : List α)
    (h : lexDiffLT l₁ l₂) : lexDiffLT l₁ (l₂ ++ t) := by
  induction l₁ generalizing l₂ with
  | nil => exact h.elim
  | cons a as ih =>
    cases l₂ with
    | nil => exact h.elim
    | cons b bs =>
      unfold lexDiffLT at h ⊢
      rcases h with hab | ⟨rfl, h'⟩
      · exact Or.inl hab
      · exact Or.inr ⟨rfl, ih h'⟩

lemma lexDiffLT_append_step {α : Type} [LinearOrder α] (p : List α) {a b : α} (hab : a < b) :
    lexDiffLT (p ++ [a]) (p ++ [b]) := by
  induction p with
  | nil => exact Or.inl hab
  | cons x xs ih => exact Or.inr ⟨rfl, ih⟩

lemma lexDiffLT_trichotomy_of_length_eq {α : Type} [LinearOrder α] {l₁ l₂ : List α}
    (hlen : l₁.length = l₂.length) :
    lexDiffLT l₁ l₂ ∨ l₁ = l₂ ∨ lexDiffLT l₂ l₁ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => exact Or.inr (Or.inl rfl)
    | cons _ _ => simp at hlen
  | cons a as ih =>
    cases l₂ with
    | nil => simp at hlen
    | cons b bs =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      rcases lt_trichotomy a b with hab | rfl | hba
      · exact Or.inl (Or.inl hab)
      · rcases ih hlen with h1 | rfl | h2
        · exact Or.inl (Or.inr ⟨rfl, h1⟩)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inr ⟨rfl, h2⟩))
      · exact Or.inr (Or.inr (Or.inl hba))

lemma lexDiffLT_of_append_same_last {α : Type} [LinearOrder α] {l p : List α} {y : α}
    (hlt : lexDiffLT l (p ++ [y])) (hlen : l.length = p.length + 1) (hlast : l.getLast? = some y) :
    lexDiffLT l p := by
  induction p generalizing l with
  | nil =>
    cases l with
    | nil => simp at hlen
    | cons a as =>
      cases as with
      | nil =>
        simp only [List.getLast?_singleton, Option.some.injEq] at hlast
        rw [hlast] at hlt
        exact (lexDiffLT_irrefl [y] hlt).elim
      | cons _ _ => simp at hlen
  | cons b bs ih =>
    cases l with
    | nil => simp at hlen
    | cons a as =>
      simp only [List.cons_append, lexDiffLT] at hlt
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      rcases hlt with hab | ⟨rfl, hlt'⟩
      · exact Or.inl hab
      · refine Or.inr ⟨rfl, ih hlt' hlen ?_⟩
        cases as with
        | nil => simp at hlen
        | cons c cs => simpa using hlast

lemma lexDiffLT_cancel_prefix_append_singleton {α : Type} [LinearOrder α] {p : List α} {a b : α}
    (h : lexDiffLT (p ++ [a]) (p ++ [b])) : a < b := by
  induction p with
  | nil =>
    unfold lexDiffLT at h
    rcases h with hab | ⟨_, hfalse⟩
    · exact hab
    · exact hfalse.elim
  | cons x xs ih =>
    unfold lexDiffLT at h
    rcases h with hlt | ⟨_, h'⟩
    · exact (lt_irrefl x hlt).elim
    · exact ih h'

lemma not_lexDiffLT_prefix_left {α : Type} [LinearOrder α] (p t : List α) :
    ¬ lexDiffLT p (p ++ t) := by
  induction p with
  | nil => simp [lexDiffLT]
  | cons a as ih =>
    intro h
    unfold lexDiffLT at h
    rcases h with hlt | ⟨_, h'⟩
    · exact lt_irrefl a hlt
    · exact ih h'

lemma not_lexDiffLT_prefix_right {α : Type} [LinearOrder α] (p t : List α) :
    ¬ lexDiffLT (p ++ t) p := by
  induction p with
  | nil => cases t <;> simp [lexDiffLT]
  | cons a as ih =>
    intro h
    unfold lexDiffLT at h
    rcases h with hlt | ⟨_, h'⟩
    · exact lt_irrefl a hlt
    · exact ih h'

/-! ### Stars-and-bars combinatorics on `List ℕ` -/

/-- All lists of natural numbers of length `n` with sum at most `p`. -/
@[expose] def rankLists : ℕ → ℕ → Finset (List ℕ)
  | 0, _ => {[]}
  | n + 1, p =>
      (Finset.range (p + 1)).biUnion (fun a => (rankLists n (p - a)).image (fun l => a :: l))

lemma mem_rankLists_iff (n p : ℕ) (l : List ℕ) :
    l ∈ rankLists n p ↔ l.length = n ∧ l.sum ≤ p := by
  induction n generalizing p l with
  | zero =>
    simp only [rankLists, Finset.mem_singleton]
    constructor
    · rintro rfl; simp
    · rintro ⟨hlen, _⟩; exact List.eq_nil_of_length_eq_zero hlen
  | succ m ih =>
    simp only [rankLists, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨a, ha, t, ht, rfl⟩
      obtain ⟨htlen, htsum⟩ := (ih (p - a) t).mp ht
      simp only [List.length_cons, List.sum_cons]
      exact ⟨by omega, by omega⟩
    · rintro ⟨hlen, hsum⟩
      cases l with
      | nil => simp at hlen
      | cons a t =>
        simp only [List.length_cons, Nat.succ.injEq] at hlen
        simp only [List.sum_cons] at hsum
        exact ⟨a, by omega, t, (ih (p - a) t).mpr ⟨hlen, by omega⟩, rfl⟩

lemma sum_choose_diag (n p : ℕ) :
    (∑ j ∈ Finset.range (p + 1), (n + j).choose j) = (n + 1 + p).choose p := by
  induction p with
  | zero => simp
  | succ q ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : n + 1 + (q + 1) = (n + 1 + q) + 1 := by omega
    have h2 : n + (q + 1) = n + 1 + q := by omega
    rw [h1, h2, Nat.choose_succ_succ]

lemma card_rankLists (n p : ℕ) : (rankLists n p).card = (n + p).choose p := by
  induction n generalizing p with
  | zero => simp [rankLists]
  | succ m ih =>
    unfold rankLists
    rw [Finset.card_biUnion]
    · have hcard_img : ∀ a ∈ Finset.range (p + 1),
          ((rankLists m (p - a)).image (fun l => a :: l)).card = (m + (p - a)).choose (p - a) := by
        intro a _
        rw [Finset.card_image_of_injective _ (fun _ _ h => (List.cons.inj h).2), ih]
      rw [Finset.sum_congr rfl hcard_img]
      have hrev : (∑ a ∈ Finset.range (p + 1), (m + (p - a)).choose (p - a)) =
          ∑ j ∈ Finset.range (p + 1), (m + j).choose j := by
        refine Finset.sum_bij (fun a _ => p - a)
          (fun a ha => Finset.mem_range.mpr (by have := Finset.mem_range.mp ha; omega))
          (fun a ha b hb h => by
            have := Finset.mem_range.mp ha; have := Finset.mem_range.mp hb; omega)
          (fun j hj => ⟨p - j, Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega),
            by have := Finset.mem_range.mp hj; omega⟩)
          (fun _ _ => rfl)
      rw [hrev, sum_choose_diag]
    · intro a _ b _ hab
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro l hl1 hl2
      rcases Finset.mem_image.mp hl1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hl2 with ⟨_, _, heq⟩
      exact hab (List.cons.inj heq).1.symm

/-! ### Upward paths and pieces `Piece G o F v` -/

/-- `IsUpPath G o F v l` means `l` is a nonempty upward path in `F` starting at `v`:
all vertices belong to `F`, consecutive vertices are adjacent, and `dist o` increases by `1` at each step. -/
@[expose] def IsUpPath {V : Type} (G : SimpleGraph V) (o : V) (F : Set V) (v : V) : List V → Prop
  | [] => False
  | [x] => x = v ∧ x ∈ F
  | a :: b :: rest =>
      a = v ∧ a ∈ F ∧ G.Adj a b ∧ G.dist o b = G.dist o a + 1 ∧ IsUpPath G o F b (b :: rest)

lemma isUpPath_head {V : Type} {G : SimpleGraph V} {o : V} {F : Set V} {v : V} {l : List V}
    (h : IsUpPath G o F v l) : l.head? = some v := by
  cases l with
  | nil => exact h.elim
  | cons a rest =>
    cases rest with
    | nil => simp [h.1]
    | cons b bs => simp [h.1]

lemma isUpPath_mem_F {V : Type} {G : SimpleGraph V} {o : V} {F : Set V} {v : V} {l : List V}
    (h : IsUpPath G o F v l) : ∀ x ∈ l, x ∈ F := by
  induction l generalizing v with
  | nil => exact h.elim
  | cons a rest ih =>
    cases rest with
    | nil =>
      intro x hx
      simp only [List.mem_singleton] at hx
      subst hx; exact h.2
    | cons b bs =>
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact h.2.1
      · exact ih h.2.2.2.2 x hx'

lemma isUpPath_last_dist {V : Type} {G : SimpleGraph V} {o : V} {F : Set V} {v x : V} {l : List V}
    (h : IsUpPath G o F v l) (hlast : l.getLast? = some x) :
    G.dist o x = G.dist o v + (l.length - 1) := by
  induction l generalizing v with
  | nil => exact h.elim
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      subst hlast
      rw [h.1]; simp
    | cons b bs =>
      have hlast' : (b :: bs).getLast? = some x := by simpa using hlast
      have hrec := ih h.2.2.2.2 hlast'
      have hstep := h.2.2.2.1
      rw [h.1] at hstep
      simp only [List.length_cons] at hrec ⊢
      omega

lemma isUpPath_append_singleton {V : Type} {G : SimpleGraph V} {o : V} {F : Set V}
    {v x y : V} {l : List V}
    (h : IsUpPath G o F v l) (hlast : l.getLast? = some x)
    (hyF : y ∈ F) (hxy : G.Adj x y) (hdist : G.dist o y = G.dist o x + 1) :
    IsUpPath G o F v (l ++ [y]) := by
  induction l generalizing v with
  | nil => exact h.elim
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      subst hlast
      exact ⟨h.1, h.2, hxy, hdist, rfl, hyF⟩
    | cons b bs =>
      have hlast' : (b :: bs).getLast? = some x := by simpa using hlast
      exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, ih h.2.2.2.2 hlast'⟩

lemma isUpPath_dropLast {V : Type} {G : SimpleGraph V} {o : V} {F : Set V}
    {v y : V} {p : List V}
    (h : IsUpPath G o F v (p ++ [y])) (hp : p ≠ []) :
    ∃ x : V, p.getLast? = some x ∧ IsUpPath G o F v p ∧ G.Adj x y ∧ G.dist o y = G.dist o x + 1 := by
  induction p generalizing v with
  | nil => exact (hp rfl).elim
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [List.cons_append, List.nil_append] at h
      exact ⟨a, by simp, ⟨h.1, h.2.1⟩, h.2.2.1, h.2.2.2.1⟩
    | cons b bs =>
      simp only [List.cons_append] at h
      obtain ⟨x, hxlast, hup, hxy, hdist⟩ := ih h.2.2.2.2 (List.cons_ne_nil b bs)
      exact ⟨x, by simpa using hxlast, ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, hup⟩, hxy, hdist⟩

lemma isUpPath_append_tail {V : Type} {G : SimpleGraph V} {o : V} {F : Set V}
    {v u : V} {p t : List V}
    (hp : IsUpPath G o F v p) (hplast : p.getLast? = some u)
    (ht : IsUpPath G o F u (u :: t)) :
    IsUpPath G o F v (p ++ t) := by
  induction p generalizing v with
  | nil => exact hp.elim
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hplast
      subst hplast
      cases t with
      | nil => simpa using hp
      | cons c cs =>
        simp only [List.cons_append, List.nil_append]
        exact ⟨hp.1, hp.2, ht.2.2.1, ht.2.2.2.1, ht.2.2.2.2⟩
    | cons b bs =>
      have hplast' : (b :: bs).getLast? = some u := by simpa using hplast
      have hrec := ih hp.2.2.2.2 hplast'
      cases hbt : bs ++ t with
      | nil =>
        have h1 : bs = [] ∧ t = [] := List.append_eq_nil_iff.mp hbt
        rcases h1 with ⟨rfl, rfl⟩
        simpa using hp
      | cons c cs =>
        simp only [List.cons_append] at hrec ⊢
        rw [hbt] at hrec ⊢
        exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hrec⟩

lemma isUpPath_split_append {V : Type} {G : SimpleGraph V} {o : V} {F : Set V}
    {v : V} {p t : List V}
    (h : IsUpPath G o F v (p ++ t)) (hp : p ≠ []) :
    ∃ u : V, p.getLast? = some u ∧ IsUpPath G o F v p ∧ IsUpPath G o F u (u :: t) := by
  induction p generalizing v with
  | nil => exact (hp rfl).elim
  | cons a rest ih =>
    cases rest with
    | nil =>
      cases t with
      | nil =>
        simp only [List.append_nil] at h
        exact ⟨a, by simp, h, ⟨rfl, h.2⟩⟩
      | cons c cs =>
        simp only [List.cons_append, List.nil_append] at h
        exact ⟨a, by simp, ⟨h.1, h.2.1⟩, ⟨rfl, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩⟩
    | cons b bs =>
      simp only [List.cons_append] at h
      obtain ⟨u, hulast, hup, hut⟩ := ih h.2.2.2.2 (List.cons_ne_nil b bs)
      exact ⟨u, by simpa using hulast, ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, hup⟩, hut⟩

/-- The piece `Q(F, v)` of vertices reachable from `v` by upward paths in `F`. -/
@[expose] def Piece {V : Type} (G : SimpleGraph V) (o : V) (F : Set V) (v : V) : Set V :=
  {x : V | ∃ l : List V, IsUpPath G o F v l ∧ l.getLast? = some x}

lemma root_mem_piece {V : Type} {G : SimpleGraph V} {o : V} {F : Set V} {v : V} (hv : v ∈ F) :
    v ∈ Piece G o F v :=
  ⟨[v], ⟨rfl, hv⟩, rfl⟩

lemma piece_subset {V : Type} {G : SimpleGraph V} {o : V} {F : Set V} {v : V} :
    Piece G o F v ⊆ F := by
  rintro x ⟨l, hl, hlast⟩
  exact isUpPath_mem_F hl x (List.mem_of_getLast? hlast)

lemma piece_closed_under_children {V : Type} {G : SimpleGraph V} {o : V} {F : Set V} {v : V}
    {x y : V} (hx : x ∈ Piece G o F v) (hyF : y ∈ F) (hxy : G.Adj x y)
    (hdist : G.dist o y = G.dist o x + 1) :
    y ∈ Piece G o F v := by
  obtain ⟨l, hl, hlast⟩ := hx
  exact ⟨l ++ [y], isUpPath_append_singleton hl hlast hyF hxy hdist, by simp⟩

lemma parentClosed_sdiff_piece {V : Type} {G : SimpleGraph V} {o : V} {F : Set V}
    (hF : IsParentClosed G o F) (v : V) :
    IsParentClosed G o (F \ Piece G o F v) := by
  rintro x ⟨hxF, hxnotQ⟩ z hxz hpar
  refine ⟨hF x hxF z hxz hpar, fun hzQ => hxnotQ ?_⟩
  exact piece_closed_under_children hzQ hxF hxz.symm (by omega)

/-- Every vertex has only finitely many upward paths of fixed length `k` from `v`. -/
lemma finite_upPaths_of_length {V : Type} {G : SimpleGraph V}
    [∀ v : V, Fintype (G.neighborSet v)] (o : V) (F : Set V) (v : V) (k : ℕ) :
    Set.Finite {l : List V | IsUpPath G o F v l ∧ l.length = k + 1} := by
  induction k with
  | zero =>
    refine (Set.finite_singleton [v]).subset ?_
    rintro l ⟨hl, hlen⟩
    cases l with
    | nil => simp at hlen
    | cons a rest =>
      cases rest with
      | nil => rw [Set.mem_singleton_iff, hl.1]
      | cons _ _ => simp at hlen
  | succ m ih =>
    have hsub : {l : List V | IsUpPath G o F v l ∧ l.length = m + 2} ⊆
        ⋃ p ∈ {l : List V | IsUpPath G o F v l ∧ l.length = m + 1},
          ⋃ y ∈ (match p.getLast? with | some x => G.neighborSet x | none => ∅),
            {p ++ [y]} := by
      rintro l ⟨hl, hlen⟩
      have hne : l ≠ [] := by intro h; rw [h] at hlen; simp at hlen
      have hsplit : l = l.dropLast ++ [l.getLast hne] := (List.dropLast_append_getLast hne).symm
      set p := l.dropLast
      set y := l.getLast hne
      have hp_len : p.length = m + 1 := by simp [p, hlen]
      have hp_ne : p ≠ [] := by intro h; rw [h] at hp_len; simp at hp_len
      rw [hsplit] at hl
      obtain ⟨x, hxlast, hup, hxy, _⟩ := isUpPath_dropLast hl hp_ne
      refine Set.mem_biUnion ⟨hup, hp_len⟩ ?_
      rw [hxlast]
      exact Set.mem_biUnion hxy (by rw [hsplit]; rfl)
    refine (ih.biUnion fun p _ => ?_).subset hsub
    cases p.getLast? with
    | none => simp
    | some x =>
      exact (Set.toFinite (G.neighborSet x)).biUnion (fun y _ => Set.finite_singleton _)

/-- Every `x ∈ Piece G o F v` has a finite nonempty set of upward paths from `v` to `x` in `F`. -/
lemma finite_upPaths_to {V : Type} {G : SimpleGraph V}
    [∀ v : V, Fintype (G.neighborSet v)] (o : V) (F : Set V) (v x : V) :
    Set.Finite {l : List V | IsUpPath G o F v l ∧ l.getLast? = some x} := by
  refine (finite_upPaths_of_length (G := G) o F v (G.dist o x - G.dist o v)).subset ?_
  rintro l ⟨hl, hlast⟩
  have hdist := isUpPath_last_dist hl hlast
  have hlen_pos : 1 ≤ l.length := by
    cases l with
    | nil => exact hl.elim
    | cons _ _ => simp
  exact ⟨hl, by omega⟩

/-! ### Unique lexicographically first upward path and rank inequality (Lemma 2.1) -/

/-- Any finite nonempty set of equal-length lists has a unique minimum under `lexDiffLT`. -/
lemma exists_min_lexDiffLT {α : Type} [LinearOrder α] {S : Set (List α)}
    (hfin : S.Finite) (hne : S.Nonempty) (hlen : ∀ l₁ ∈ S, ∀ l₂ ∈ S, l₁.length = l₂.length) :
    ∃ m ∈ S, ∀ l ∈ S, l = m ∨ lexDiffLT m l := by
  classical
  set T := hfin.toFinset
  have hTne : T.Nonempty := by
    obtain ⟨x, hx⟩ := hne
    exact ⟨x, hfin.mem_toFinset.mpr hx⟩
  suffices h : ∀ (A : Finset (List α)), A.Nonempty → (∀ l₁ ∈ A, ∀ l₂ ∈ A, l₁.length = l₂.length) →
      ∃ m ∈ A, ∀ l ∈ A, l = m ∨ lexDiffLT m l by
    obtain ⟨m, hm, hmin⟩ := h T hTne (fun l₁ h1 l₂ h2 =>
      hlen l₁ (hfin.mem_toFinset.mp h1) l₂ (hfin.mem_toFinset.mp h2))
    exact ⟨m, hfin.mem_toFinset.mp hm, fun l hl => hmin l (hfin.mem_toFinset.mpr hl)⟩
  intro A
  induction A using Finset.induction_on with
  | empty => intro h; exact (Finset.not_nonempty_empty h).elim
  | @insert a B ha ih =>
    intro _ hlenA
    by_cases hB : B.Nonempty
    · obtain ⟨m, hmB, hminB⟩ := ih hB (fun l₁ h1 l₂ h2 =>
        hlenA l₁ (Finset.mem_insert_of_mem h1) l₂ (Finset.mem_insert_of_mem h2))
      have hlen_am : a.length = m.length :=
        hlenA a (Finset.mem_insert_self _ _) m (Finset.mem_insert_of_mem hmB)
      rcases lexDiffLT_trichotomy_of_length_eq hlen_am with hlt | rfl | hgt
      · refine ⟨a, Finset.mem_insert_self _ _, fun l hl => ?_⟩
        rcases Finset.mem_insert.mp hl with rfl | hlB
        · exact Or.inl rfl
        · rcases hminB l hlB with rfl | hml
          · exact Or.inr hlt
          · exact Or.inr (lexDiffLT_trans hlt hml)
      · refine ⟨a, Finset.mem_insert_self _ _, fun l hl => ?_⟩
        rcases Finset.mem_insert.mp hl with rfl | hlB
        · exact Or.inl rfl
        · exact hminB l hlB
      · refine ⟨m, Finset.mem_insert_of_mem hmB, fun l hl => ?_⟩
        rcases Finset.mem_insert.mp hl with rfl | hlB
        · exact Or.inr hgt
        · exact hminB l hlB
    · have hB_empty : B = ∅ := Finset.not_nonempty_iff_eq_empty.mp hB
      subst hB_empty
      exact ⟨a, Finset.mem_insert_self _ _, fun l hl => Or.inl (Finset.mem_singleton.mp hl)⟩

/-- Arbitrary linear order on any type `V`, derived from `WellOrderingRel`. -/
@[instance_reducible, expose] def arbLinearOrder (V : Type) : LinearOrder V :=
  open Classical in linearOrderOfSTO WellOrderingRel

/-- The lexicographically first upward path from `v` to `x` in `F` (returns `[]` outside `Piece`). -/
@[expose] def firstPath {V : Type} [LinearOrder V] (G : SimpleGraph V)
    [∀ v : V, Fintype (G.neighborSet v)] (o : V) (F : Set V) (v x : V) : List V :=
  open Classical in
  if hx : x ∈ Piece G o F v then
    Classical.choose (exists_min_lexDiffLT
      (finite_upPaths_to o F v x) hx (fun l₁ h1 l₂ h2 => by
        have hd1 := isUpPath_last_dist h1.1 h1.2
        have hd2 := isUpPath_last_dist h2.1 h2.2
        have hp1 : 1 ≤ l₁.length := by cases l₁ with | nil => exact h1.1.elim | cons _ _ => simp
        have hp2 : 1 ≤ l₂.length := by cases l₂ with | nil => exact h2.1.elim | cons _ _ => simp
        omega))
  else []

lemma firstPath_spec {V : Type} [LinearOrder V] {G : SimpleGraph V}
    [∀ v : V, Fintype (G.neighborSet v)] {o : V} {F : Set V} {v x : V}
    (hx : x ∈ Piece G o F v) :
    IsUpPath G o F v (firstPath G o F v x) ∧
    (firstPath G o F v x).getLast? = some x ∧
    ∀ l : List V, IsUpPath G o F v l → l.getLast? = some x →
      l = firstPath G o F v x ∨ lexDiffLT (firstPath G o F v x) l := by
  unfold firstPath
  classical
  simp only [hx, ↓reduceDIte]
  have hspec := Classical.choose_spec (exists_min_lexDiffLT
    (finite_upPaths_to o F v x) hx (fun l₁ h1 l₂ h2 => by
      have hd1 := isUpPath_last_dist h1.1 h1.2
      have hd2 := isUpPath_last_dist h2.1 h2.2
      have hp1 : 1 ≤ l₁.length := by cases l₁ with | nil => exact h1.1.elim | cons _ _ => simp
      have hp2 : 1 ≤ l₂.length := by cases l₂ with | nil => exact h2.1.elim | cons _ _ => simp
      omega))
  exact ⟨hspec.1.1, hspec.1.2, fun l h1 h2 => hspec.2 l ⟨h1, h2⟩⟩

lemma firstPath_root {V : Type} [LinearOrder V] {G : SimpleGraph V}
    [∀ v : V, Fintype (G.neighborSet v)] {o : V} {F : Set V} {v : V} (hv : v ∈ F) :
    firstPath G o F v v = [v] := by
  have hspec := firstPath_spec (G := G) (o := o) (F := F) (root_mem_piece hv)
  have hdist := isUpPath_last_dist hspec.1 hspec.2.1
  have hlen : (firstPath G o F v v).length = 1 := by
    cases hl : firstPath G o F v v with
    | nil => rw [hl] at hspec; exact hspec.1.elim
    | cons a rest =>
      rw [hl] at hdist; simp only [List.length_cons] at hdist ⊢; omega
  cases hl : firstPath G o F v v with
  | nil => rw [hl] at hlen; simp at hlen
  | cons a rest =>
    cases rest with
    | nil =>
      rw [hl] at hspec
      rw [hspec.1.1]
    | cons _ _ => rw [hl] at hlen; simp at hlen

lemma firstPath_length {V : Type} [LinearOrder V] {G : SimpleGraph V}
    [∀ v : V, Fintype (G.neighborSet v)] {o : V} {F : Set V} {v x : V}
    (hx : x ∈ Piece G o F v) :
    (firstPath G o F v x).length = G.dist o x - G.dist o v + 1 := by
  have hspec := firstPath_spec (G := G) (o := o) (F := F) hx
  have hdist := isUpPath_last_dist hspec.1 hspec.2.1
  have hpos : 1 ≤ (firstPath G o F v x).length := by
    cases hl : firstPath G o F v x with
    | nil => rw [hl] at hspec; exact hspec.1.elim
    | cons _ _ => simp
  omega

lemma firstPath_prefix_eq {V : Type} [LinearOrder V] {G : SimpleGraph V}
    [∀ v : V, Fintype (G.neighborSet v)] {o : V} {F : Set V} {v x u : V}
    (hx : x ∈ Piece G o F v) {p t : List V} (hp : p ≠ [])
    (heq : firstPath G o F v x = p ++ t) (hlast : p.getLast? = some u) :
    u ∈ Piece G o F v ∧ firstPath G o F v u = p := by
  have hspec := firstPath_spec (G := G) (o := o) (F := F) hx
  have hup_pt : IsUpPath G o F v (p ++ t) := by rw [← heq]; exact hspec.1
  obtain ⟨u', hu'last, hup_p, hup_t⟩ := isUpPath_split_append hup_pt hp
  have hu_eq : u' = u := Option.some.inj (hu'last.symm.trans hlast)
  subst u'
  have hu_mem : u ∈ Piece G o F v := ⟨p, hup_p, hlast⟩
  refine ⟨hu_mem, ?_⟩
  have hspec_u := firstPath_spec (G := G) (o := o) (F := F) hu_mem
  rcases hspec_u.2.2 p hup_p hlast with hpeq | hplt
  · exact hpeq.symm
  · -- Replace `p` by `firstPath u` to get a strictly earlier path to `x`!
    have hcand : IsUpPath G o F v (firstPath G o F v u ++ t) :=
      isUpPath_append_tail hspec_u.1 hspec_u.2.1 hup_t
    have hcand_last : (firstPath G o F v u ++ t).getLast? = some x := by
      cases t with
      | nil =>
        simp only [List.append_nil] at heq ⊢
        have hxu : x = u := Option.some.inj (hspec.2.1.symm.trans (by rw [heq]; exact hlast))
        rw [hxu]; exact hspec_u.2.1
      | cons c cs =>
        have hne : c :: cs ≠ [] := List.cons_ne_nil c cs
        rw [List.getLast?_append_of_ne_nil _ hne]
        have hxlast := hspec.2.1
        rw [heq, List.getLast?_append_of_ne_nil _ hne] at hxlast
        exact hxlast
    have hlt_x : lexDiffLT (firstPath G o F v u ++ t) (firstPath G o F v x) := by
      rw [heq]
      exact lexDiffLT_append_right t (lexDiffLT_append_left t hplt)
    rcases hspec.2.2 _ hcand hcand_last with h1 | h2
    · rw [h1] at hlt_x; exact (lexDiffLT_irrefl _ hlt_x).elim
    · exact (lexDiffLT_irrefl _ (lexDiffLT_trans h2 hlt_x)).elim

/-- Tree children of `x` in the ordered geodesic tree of `Piece G o F v`. -/
@[expose] def IsTreeChild {V : Type} [LinearOrder V] (G : SimpleGraph V)
    [∀ v : V, Fintype (G.neighborSet v)] (o : V) (F : Set V) (v x y : V) : Prop :=
  x ∈ Piece G o F v ∧ y ∈ Piece G o F v ∧ firstPath G o F v y = firstPath G o F v x ++ [y]

lemma isTreeChild_adj_dist {V : Type} [LinearOrder V] {G : SimpleGraph V}
    [∀ v : V, Fintype (G.neighborSet v)] {o : V} {F : Set V} {v x y : V}
    (h : IsTreeChild G o F v x y) :
    G.Adj x y ∧ G.dist o y = G.dist o x + 1 ∧ y ∈ F := by
  have hspec_x := firstPath_spec (G := G) (o := o) (F := F) h.1
  have hspec_y := firstPath_spec (G := G) (o := o) (F := F) h.2.1
  have hne : firstPath G o F v x ≠ [] := by
    intro he; rw [he] at hspec_x; exact hspec_x.1.elim
  have hup := hspec_y.1
  rw [h.2.2] at hup
  obtain ⟨x', hx'last, _, hxy, hdist⟩ := isUpPath_dropLast hup hne
  have hx_eq : x' = x := Option.some.inj (hx'last.symm.trans hspec_x.2.1)
  subst hx_eq
  exact ⟨hxy, hdist, piece_subset h.2.1⟩

/-- Every non-root vertex `y ∈ Piece` has a unique tree parent `x`. -/
lemma exists_unique_treeParent {V : Type} [LinearOrder V] {G : SimpleGraph V}
    [∀ v : V, Fintype (G.neighborSet v)] {o : V} {F : Set V} {v y : V}
    (hy : y ∈ Piece G o F v) (hne : y ≠ v) :
    ∃! x : V, IsTreeChild G o F v x y := by
  have hspec_y := firstPath_spec (G := G) (o := o) (F := F) hy
  have hpy_ne : firstPath G o F v y ≠ [] := by
    intro h; rw [h] at hspec_y; exact hspec_y.1.elim
  have hsplit := (List.dropLast_append_getLast hpy_ne).symm
  have hlast_y : (firstPath G o F v y).getLast hpy_ne = y := by
    have h1 := List.getLast?_eq_some_getLast hpy_ne
    exact Option.some.inj (h1.symm.trans hspec_y.2.1)
  rw [hlast_y] at hsplit
  set p := (firstPath G o F v y).dropLast
  have hp_ne : p ≠ [] := by
    intro hp0
    rw [hp0, List.nil_append] at hsplit
    have hhead := isUpPath_head hspec_y.1
    rw [hsplit] at hhead
    simp only [List.head?_cons, Option.some.injEq] at hhead
    exact hne hhead
  have hup := hspec_y.1
  rw [hsplit] at hup
  obtain ⟨x, hxlast, _, _, _⟩ := isUpPath_dropLast hup hp_ne
  obtain ⟨hxQ, hfx⟩ := firstPath_prefix_eq hy hp_ne hsplit hxlast
  refine ⟨x, ⟨hxQ, hy, by rw [hfx]; exact hsplit⟩, ?_⟩
  intro x' hx'
  have heq : firstPath G o F v x' ++ [y] = firstPath G o F v x ++ [y] :=
    hx'.2.2.symm.trans (by rw [hfx]; exact hsplit)
  have hpx : firstPath G o F v x' = firstPath G o F v x :=
    List.append_inj_left' heq rfl
  have hl1 := (firstPath_spec (G := G) (o := o) (F := F) hx'.1).2.1
  have hl2 := (firstPath_spec (G := G) (o := o) (F := F) hxQ).2.1
  rw [hpx] at hl1
  exact Option.some.inj (hl1.symm.trans hl2)

/-- Earlier set `E_x = {u ∈ Piece | lexDiffLT (firstPath u) (firstPath x)}`. -/
@[expose] def earlierSet {V : Type} [LinearOrder V] (G : SimpleGraph V)
    [∀ v : V, Fintype (G.neighborSet v)] (o : V) (F : Set V) (v x : V) : Set V :=
  {u : V | u ∈ Piece G o F v ∧ lexDiffLT (firstPath G o F v u) (firstPath G o F v x)}

/-- `F_x = F \ E_x`. -/
@[expose] def loweredSet {V : Type} [LinearOrder V] (G : SimpleGraph V)
    [∀ v : V, Fintype (G.neighborSet v)] (o : V) (F : Set V) (v x : V) : Set V :=
  F \ earlierSet G o F v x

lemma earlierSet_closed_under_children {V : Type} [LinearOrder V] {G : SimpleGraph V}
    [∀ v : V, Fintype (G.neighborSet v)] {o : V} {F : Set V} {v x u w : V}
    (hu : u ∈ earlierSet G o F v x) (hwF : w ∈ F) (huw : G.Adj u w)
    (hdist : G.dist o w = G.dist o u + 1) :
    w ∈ earlierSet G o F v x := by
  have hwQ : w ∈ Piece G o F v := piece_closed_under_children hu.1 hwF huw hdist
  refine ⟨hwQ, ?_⟩
  have hspec_u := firstPath_spec (G := G) (o := o) (F := F) hu.1
  have hcand : IsUpPath G o F v (firstPath G o F v u ++ [w]) :=
    isUpPath_append_singleton hspec_u.1 hspec_u.2.1 hwF huw hdist
  have hlt_cand : lexDiffLT (firstPath G o F v u ++ [w]) (firstPath G o F v x) :=
    lexDiffLT_append_left [w] hu.2
  have hspec_w := firstPath_spec (G := G) (o := o) (F := F) hwQ
  rcases hspec_w.2.2 _ hcand (by simp) with heq | hlt
  · rw [← heq]; exact hlt_cand
  · exact lexDiffLT_trans hlt hlt_cand

lemma parentClosed_loweredSet {V : Type} [LinearOrder V] {G : SimpleGraph V}
    [∀ v : V, Fintype (G.neighborSet v)] {o : V} {F : Set V} (hF : IsParentClosed G o F)
    (v x : V) : IsParentClosed G o (loweredSet G o F v x) := by
  rintro w ⟨hwF, hwNotE⟩ u hwu hpar
  refine ⟨hF w hwF u hwu hpar, fun huE => hwNotE ?_⟩
  exact earlierSet_closed_under_children huE hwF hwu.symm (by omega)

lemma mem_loweredSet_self {V : Type} [LinearOrder V] {G : SimpleGraph V}
    [∀ v : V, Fintype (G.neighborSet v)] {o : V} {F : Set V} {v x : V}
    (hx : x ∈ Piece G o F v) : x ∈ loweredSet G o F v x :=
  ⟨piece_subset hx, fun h => lexDiffLT_irrefl _ h.2⟩

lemma earlierSet_root_empty {V : Type} [LinearOrder V] {G : SimpleGraph V}
    [∀ v : V, Fintype (G.neighborSet v)] {o : V} {F : Set V} {v : V} (hv : v ∈ F) :
    earlierSet G o F v v = ∅ := by
  ext u
  simp only [earlierSet, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨huQ, hlt⟩
  rw [firstPath_root hv] at hlt
  have hhead := isUpPath_head (firstPath_spec (G := G) (o := o) (F := F) huQ).1
  cases hl : firstPath G o F v u with
  | nil => rw [hl] at hhead; simp at hhead
  | cons a rest =>
    rw [hl] at hhead hlt
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    unfold lexDiffLT at hlt
    rcases hlt with h1 | ⟨_, h2⟩
    · exact lt_irrefl a h1
    · cases rest <;> exact h2

lemma childIn_loweredSet_iff_treeChild {V : Type} [LinearOrder V] {G : SimpleGraph V}
    [∀ v : V, Fintype (G.neighborSet v)] {o : V} {F : Set V} {v x : V}
    (hx : x ∈ Piece G o F v) (z : G.neighborSet x) :
    (G.dist o z.1 = G.dist o x + 1 ∧ z.1 ∈ loweredSet G o F v x) ↔
    IsTreeChild G o F v x z.1 := by
  constructor
  · rintro ⟨hdist, hzF, hzNotE⟩
    have hzQ : z.1 ∈ Piece G o F v := piece_closed_under_children hx hzF z.2 hdist
    refine ⟨hx, hzQ, ?_⟩
    have hspec_x := firstPath_spec (G := G) (o := o) (F := F) hx
    have hspec_z := firstPath_spec (G := G) (o := o) (F := F) hzQ
    have hcand : IsUpPath G o F v (firstPath G o F v x ++ [z.1]) :=
      isUpPath_append_singleton hspec_x.1 hspec_x.2.1 hzF z.2 hdist
    rcases hspec_z.2.2 _ hcand (by simp) with heq | hlt
    · exact heq.symm
    · exfalso
      apply hzNotE
      refine ⟨hzQ, lexDiffLT_of_append_same_last hlt ?_ hspec_z.2.1⟩
      rw [firstPath_length hzQ, firstPath_length hx]
      have hx_dist : G.dist o v ≤ G.dist o x := by
        have := isUpPath_last_dist hspec_x.1 hspec_x.2.1; omega
      omega
  · intro htc
    obtain ⟨_, hdist, hzF⟩ := isTreeChild_adj_dist htc
    refine ⟨hdist, hzF, ?_⟩
    rintro ⟨_, hlt⟩
    rw [htc.2.2] at hlt
    exact not_lexDiffLT_prefix_right _ _ hlt

/-- Tree child count `c_x`. -/
@[expose] def treeChildCount {V : Type} [LinearOrder V] (G : SimpleGraph V)
    [∀ v : V, Fintype (G.neighborSet v)] (o : V) (F : Set V) (v x : V) : ℕ :=
  open Classical in (Finset.univ.filter (fun z : G.neighborSet x => IsTreeChild G o F v x z.1)).card

/-- Earlier horizontal neighbor count `b_x` (horizontal neighbors outside `F`, or in `Piece` with earlier `firstPath`). -/
@[expose] def earlierHorizCount {V : Type} [LinearOrder V] (G : SimpleGraph V)
    [∀ v : V, Fintype (G.neighborSet v)] (o : V) (F : Set V) (v x : V) : ℕ :=
  open Classical in (Finset.univ.filter (fun z : G.neighborSet x =>
    G.dist o z.1 = G.dist o x ∧
    (z.1 ∉ F ∨ (z.1 ∈ Piece G o F v ∧ lexDiffLT (firstPath G o F v z.1) (firstPath G o F v x))))).card

/-- Tree rank `j(x, y)`: number of tree children `w` of `x` with `w < y`. -/
@[expose] def treeRank {V : Type} [LinearOrder V] (G : SimpleGraph V)
    [∀ v : V, Fintype (G.neighborSet v)] (o : V) (F : Set V) (v x y : V) : ℕ :=
  open Classical in (Finset.univ.filter (fun w : G.neighborSet x =>
    IsTreeChild G o F v x w.1 ∧ w.1 < y)).card

/-- Rank sequence along `firstPath x` from `v` to `x`. -/
@[expose] def pathRankList {V : Type} [LinearOrder V] (G : SimpleGraph V)
    [∀ v : V, Fintype (G.neighborSet v)] (o : V) (F : Set V) (v : V) : List V → List ℕ
  | [] => []
  | [_] => []
  | a :: b :: rest => treeRank G o F v a b :: pathRankList G o F v (b :: rest)

/-- Rank sequence of `x ∈ Piece`. -/
@[expose] def rankSeq {V : Type} [LinearOrder V] (G : SimpleGraph V)
    [∀ v : V, Fintype (G.neighborSet v)] (o : V) (F : Set V) (v x : V) : List ℕ :=
  pathRankList G o F v (firstPath G o F v x)

/-- Rank sum `q_x` along `firstPath x`. -/
@[expose] def rankSum {V : Type} [LinearOrder V] (G : SimpleGraph V)
    [∀ v : V, Fintype (G.neighborSet v)] (o : V) (F : Set V) (v x : V) : ℕ :=
  (rankSeq G o F v x).sum

/-- `σ(x) = (c_x - a_x - b_x) / D_x`. -/
@[expose] def sigmaFn {V : Type} [LinearOrder V] (G : SimpleGraph V)
    [∀ v : V, Fintype (G.neighborSet v)] (o : V) (F : Set V) (v x : V) : ℝ :=
  ((treeChildCount G o F v x : ℝ) - (parentCount G o x : ℝ) - (earlierHorizCount G o F v x : ℝ)) /
    (Fintype.card (G.neighborSet x) : ℝ)

lemma sigmaFn_eq_laplacian {V : Type} [LinearOrder V] {G : SimpleGraph V}
    [∀ v : V, Fintype (G.neighborSet v)] (hconn : G.Connected) {o : V} {F : Set V}
    (hF : IsParentClosed G o F) {v x : V} (hx : x ∈ Piece G o F v) :
    sigmaFn G o F v x = graphLaplacian G (loweredDist G o (loweredSet G o F v x)) x := by
  rw [graphLaplacian_loweredDist hconn o (parentClosed_loweredSet hF v x) (mem_loweredSet_self hx)]
  unfold sigmaFn
  have hc : childCountIn G o (loweredSet G o F v x) x = treeChildCount G o F v x := by
    unfold childCountIn treeChildCount
    classical
    congr 1; ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact childIn_loweredSet_iff_treeChild hx z
  have hb : horizCountOut G o (loweredSet G o F v x) x = earlierHorizCount G o F v x := by
    unfold horizCountOut earlierHorizCount loweredSet earlierSet
    classical
    congr 1; ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_sdiff, Set.mem_ofPred_eq]
    by_cases hzF : z.1 ∈ F <;> simp [hzF]
  rw [hc, hb]

lemma pathRankList_length {V : Type} [LinearOrder V] (G : SimpleGraph V)
    [∀ v : V, Fintype (G.neighborSet v)] (o : V) (F : Set V) (v : V) (l : List V) :
    (pathRankList G o F v l).length = l.length - 1 := by
  induction l with
  | nil => simp [pathRankList]
  | cons a rest ih =>
    cases rest with
    | nil => simp [pathRankList]
    | cons b bs =>
      simp only [pathRankList, List.length_cons] at ih ⊢
      omega

lemma pathRankList_append_singleton {V : Type} [LinearOrder V] (G : SimpleGraph V)
    [∀ v : V, Fintype (G.neighborSet v)] (o : V) (F : Set V) (v x y : V) (p : List V)
    (hlast : p.getLast? = some x) :
    pathRankList G o F v (p ++ [y]) = pathRankList G o F v p ++ [treeRank G o F v x y] := by
  induction p with
  | nil => simp at hlast
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      subst hlast
      simp [pathRankList]
    | cons b bs =>
      have hlast' : (b :: bs).getLast? = some x := by simpa using hlast
      simp only [List.cons_append, pathRankList]
      rw [← List.cons_append, ih hlast']

lemma rankSum_treeChild {V : Type} [LinearOrder V] {G : SimpleGraph V}
    [∀ v : V, Fintype (G.neighborSet v)] {o : V} {F : Set V} {v x y : V}
    (h : IsTreeChild G o F v x y) :
    rankSum G o F v y = rankSum G o F v x + treeRank G o F v x y := by
  unfold rankSum rankSeq
  have hspec_x := firstPath_spec (G := G) (o := o) (F := F) h.1
  rw [h.2.2, pathRankList_append_singleton G o F v x y _ hspec_x.2.1, List.sum_append]
  simp

lemma rankSum_root {V : Type} [LinearOrder V] {G : SimpleGraph V}
    [∀ v : V, Fintype (G.neighborSet v)] {o : V} {F : Set V} {v : V} (hv : v ∈ F) :
    rankSum G o F v v = 0 := by
  unfold rankSum rankSeq
  rw [firstPath_root hv]
  simp [pathRankList]

lemma sigma_step_treeChild {V : Type} [LinearOrder V] {G : SimpleGraph V}
    [∀ v : V, Fintype (G.neighborSet v)] (hconn : G.Connected) (hcurv : HasNonnegLLY G)
    {o : V} {F : Set V} (hF : IsParentClosed G o F) {v x y : V}
    (htc : IsTreeChild G o F v x y) :
    sigmaFn G o F v y ≤ sigmaFn G o F v x - (treeRank G o F v x y : ℝ) / (Fintype.card (G.neighborSet x) : ℝ) := by
  obtain ⟨hxy, hdist, _⟩ := isTreeChild_adj_dist htc
  have hE_sub : earlierSet G o F v x ⊆ earlierSet G o F v y := by
    rintro u ⟨huQ, hlt⟩
    refine ⟨huQ, ?_⟩
    rw [htc.2.2]
    exact lexDiffLT_append_right [y] hlt
  have hF_sub : loweredSet G o F v y ⊆ loweredSet G o F v x :=
    Set.sdiff_subset_sdiff_right hE_sub
  have hx_Fy : x ∈ loweredSet G o F v y := by
    refine ⟨piece_subset htc.1, fun hxE => ?_⟩
    have hlt := hxE.2
    rw [htc.2.2] at hlt
    exact not_lexDiffLT_prefix_left _ _ hlt
  have hy_Fy : y ∈ loweredSet G o F v y := mem_loweredSet_self htc.2.1
  have hstep : loweredDist G o (loweredSet G o F v y) y -
      loweredDist G o (loweredSet G o F v y) x = 1 := by
    rw [loweredDist_of_mem hy_Fy, loweredDist_of_mem hx_Fy]
    have : (G.dist o y : ℝ) = (G.dist o x : ℝ) + 1 := by exact_mod_cast hdist
    linarith
  have hcomp : graphLaplacian G (loweredDist G o (loweredSet G o F v y)) y ≤
      graphLaplacian G (loweredDist G o (loweredSet G o F v y)) x :=
    lly_laplacian_comparison_proof G hconn hcurv hxy _
      (loweredDist_one_lipschitz hconn o (parentClosed_loweredSet hF v y)) hstep
  -- Compare `L h_{F_y}(x)` and `L h_{F_x}(x)`.
  have hDx_pos : (0 : ℝ) < (Fintype.card (G.neighborSet x) : ℝ) := by
    exact_mod_cast card_neighborSet_pos_of_adj hxy
  have hdiff_L :
      graphLaplacian G (loweredDist G o (loweredSet G o F v y)) x -
      graphLaplacian G (loweredDist G o (loweredSet G o F v x)) x ≤
      -((treeRank G o F v x y : ℝ) / (Fintype.card (G.neighborSet x) : ℝ)) := by
    unfold graphLaplacian
    rw [← sub_div, ← Finset.sum_sub_distrib, ← neg_div]
    apply div_le_div_of_nonneg_right _ (le_of_lt hDx_pos)
    classical
    have hpt : ∀ z : G.neighborSet x,
        (loweredDist G o (loweredSet G o F v y) z.1 - loweredDist G o (loweredSet G o F v y) x) -
        (loweredDist G o (loweredSet G o F v x) z.1 - loweredDist G o (loweredSet G o F v x) x) ≤
        if IsTreeChild G o F v x z.1 ∧ z.1 < y then (-1 : ℝ) else 0 := by
      intro z
      rw [loweredDist_of_mem hx_Fy, loweredDist_of_mem (mem_loweredSet_self htc.1)]
      by_cases hz : IsTreeChild G o F v x z.1 ∧ z.1 < y
      · simp only [hz, and_self, ↓reduceIte]
        have hzFx : z.1 ∈ loweredSet G o F v x :=
          ((childIn_loweredSet_iff_treeChild htc.1 z).mpr hz.1).2
        have hzNotFy : z.1 ∉ loweredSet G o F v y := by
          intro hmem
          apply hmem.2
          refine ⟨hz.1.2.1, ?_⟩
          rw [hz.1.2.2, htc.2.2]
          exact lexDiffLT_append_step _ hz.2
        rw [loweredDist_of_not_mem hzNotFy, loweredDist_of_mem hzFx]
        linarith
      · simp only [hz, ↓reduceIte]
        by_cases h1 : z.1 ∈ loweredSet G o F v y
        · rw [loweredDist_of_mem h1, loweredDist_of_mem (hF_sub h1)]; linarith
        · by_cases h2 : z.1 ∈ loweredSet G o F v x
          · rw [loweredDist_of_not_mem h1, loweredDist_of_mem h2]; linarith
          · rw [loweredDist_of_not_mem h1, loweredDist_of_not_mem h2]; linarith
    calc (∑ z : G.neighborSet x,
            ((loweredDist G o (loweredSet G o F v y) z.1 - loweredDist G o (loweredSet G o F v y) x) -
             (loweredDist G o (loweredSet G o F v x) z.1 - loweredDist G o (loweredSet G o F v x) x)))
        ≤ ∑ z : G.neighborSet x, if IsTreeChild G o F v x z.1 ∧ z.1 < y then (-1 : ℝ) else 0 :=
          Finset.sum_le_sum (fun z _ => hpt z)
      _ = -(treeRank G o F v x y : ℝ) := by
          unfold treeRank
          rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul]
          ring
  rw [sigmaFn_eq_laplacian hconn hF htc.2.1, sigmaFn_eq_laplacian hconn hF htc.1]
  linarith

/-- **Lemma 2.1 Eq. (2.3) (`arXiv:2612.33406`)**: For every `x ∈ Piece G o F v`,
`-1 ≤ σ(x) ≤ L h_F(v) - q_x / d`. -/
theorem rank_inequality {V : Type} [LinearOrder V] {G : SimpleGraph V}
    [∀ v : V, Fintype (G.neighborSet v)] (hconn : G.Connected)
    (d : ℕ) (hd : 1 ≤ d) (hdeg : ∀ u : V, Fintype.card (G.neighborSet u) ≤ d)
    (hcurv : HasNonnegLLY G) {o : V} {F : Set V} (hF : IsParentClosed G o F)
    {v : V} (hv : v ∈ F) (hpos : ∀ u : V, 0 < Fintype.card (G.neighborSet u)) :
    ∀ x ∈ Piece G o F v,
      -1 ≤ sigmaFn G o F v x ∧
      sigmaFn G o F v x ≤ graphLaplacian G (loweredDist G o F) v - (rankSum G o F v x : ℝ) / (d : ℝ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  -- Prove upper bound by induction on relative depth `k = dist o x - dist o v`.
  suffices hupper : ∀ k : ℕ, ∀ x ∈ Piece G o F v, G.dist o x - G.dist o v = k →
      sigmaFn G o F v x ≤ graphLaplacian G (loweredDist G o F) v - (rankSum G o F v x : ℝ) / (d : ℝ) by
    intro x hx
    refine ⟨?_, hupper (G.dist o x - G.dist o v) x hx rfl⟩
    rw [sigmaFn_eq_laplacian hconn hF hx]
    exact graphLaplacian_ge_neg_one _
      (loweredDist_one_lipschitz hconn o (parentClosed_loweredSet hF v x)) (hpos x)
  intro k
  induction k with
  | zero =>
    intro x hx h0
    have hlen := firstPath_length hx
    rw [h0] at hlen
    have hspec := firstPath_spec (G := G) (o := o) (F := F) hx
    have hxv : x = v := by
      cases hl : firstPath G o F v x with
      | nil => rw [hl] at hlen; simp at hlen
      | cons a rest =>
        cases rest with
        | nil =>
          rw [hl] at hspec
          have h1 : a = v := hspec.1.1
          have h2 : a = x := Option.some.inj hspec.2.1
          exact h2.symm.trans h1
        | cons _ _ => rw [hl] at hlen; simp at hlen
    subst x
    rw [rankSum_root hv, Nat.cast_zero, zero_div, sub_zero, sigmaFn_eq_laplacian hconn hF hx]
    have hFv : loweredSet G o F v v = F := by
      unfold loweredSet; rw [earlierSet_root_empty hv, Set.sdiff_empty]
    rw [hFv]
  | succ m ih =>
    intro y hy hm
    have hspec_y := firstPath_spec (G := G) (o := o) (F := F) hy
    have hne_yv : y ≠ v := by
      intro heq; subst heq; omega
    obtain ⟨x, htc, _⟩ := exists_unique_treeParent hy hne_yv
    obtain ⟨_, hdist_xy, _⟩ := isTreeChild_adj_dist htc
    have hx_dist : G.dist o v ≤ G.dist o x := by
      have := isUpPath_last_dist (firstPath_spec (G := G) (o := o) (F := F) htc.1).1
        (firstPath_spec (G := G) (o := o) (F := F) htc.1).2.1
      omega
    have hih := ih x htc.1 (by omega)
    have hstep := sigma_step_treeChild hconn hcurv hF htc
    have hDx_pos : (0 : ℝ) < (Fintype.card (G.neighborSet x) : ℝ) := by
      exact_mod_cast hpos x
    have hDx_le : (Fintype.card (G.neighborSet x) : ℝ) ≤ (d : ℝ) := by
      exact_mod_cast hdeg x
    have hdiv_le : (treeRank G o F v x y : ℝ) / (d : ℝ) ≤
        (treeRank G o F v x y : ℝ) / (Fintype.card (G.neighborSet x) : ℝ) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg _) hDx_pos hDx_le
    rw [rankSum_treeChild htc, Nat.cast_add, add_div]
    linarith

/-- Rank sequence uniquely identifies each vertex in `Piece G o F v`. -/
lemma rankSeq_injective_on_piece {V : Type} [LinearOrder V] {G : SimpleGraph V}
    [∀ v : V, Fintype (G.neighborSet v)] {o : V} {F : Set V} {v : V} (hv : v ∈ F) :
    ∀ x ∈ Piece G o F v, ∀ y ∈ Piece G o F v,
      rankSeq G o F v x = rankSeq G o F v y → x = y := by
  suffices h : ∀ n : ℕ, ∀ x ∈ Piece G o F v, ∀ y ∈ Piece G o F v,
      G.dist o x - G.dist o v = n → rankSeq G o F v x = rankSeq G o F v y → x = y by
    intro x hx y hy hseq
    exact h (G.dist o x - G.dist o v) x hx y hy rfl hseq
  intro n
  induction n with
  | zero =>
    intro x hx y hy hx0 hseq
    have hlen_x : (rankSeq G o F v x).length = 0 := by
      unfold rankSeq; rw [pathRankList_length, firstPath_length hx]; omega
    have hlen_y : (rankSeq G o F v y).length = 0 := by rw [← hseq, hlen_x]
    have hy0 : G.dist o y - G.dist o v = 0 := by
      unfold rankSeq at hlen_y; rw [pathRankList_length, firstPath_length hy] at hlen_y; omega
    have heq_root : ∀ z ∈ Piece G o F v, G.dist o z - G.dist o v = 0 → z = v := by
      intro z hz hz0
      have hspec := firstPath_spec (G := G) (o := o) (F := F) hz
      have hlen := firstPath_length hz
      rw [hz0] at hlen
      cases hl : firstPath G o F v z with
      | nil => rw [hl] at hlen; simp at hlen
      | cons a rest =>
        cases rest with
        | nil =>
          rw [hl] at hspec
          exact (Option.some.inj hspec.2.1).symm.trans hspec.1.1
        | cons _ _ => rw [hl] at hlen; simp at hlen
    rw [heq_root x hx hx0, heq_root y hy hy0]
  | succ m ih =>
    intro x hx y hy hxm hseq
    have hlen_x : (rankSeq G o F v x).length = m + 1 := by
      unfold rankSeq; rw [pathRankList_length, firstPath_length hx]; omega
    have hlen_y : (rankSeq G o F v y).length = m + 1 := by rw [← hseq, hlen_x]
    have hym : G.dist o y - G.dist o v = m + 1 := by
      unfold rankSeq at hlen_y; rw [pathRankList_length, firstPath_length hy] at hlen_y; omega
    have hne_x : x ≠ v := by intro h; subst h; omega
    have hne_y : y ≠ v := by intro h; subst h; omega
    obtain ⟨px, htcx, _⟩ := exists_unique_treeParent hx hne_x
    obtain ⟨py, htcy, _⟩ := exists_unique_treeParent hy hne_y
    have hseq_x : rankSeq G o F v x = rankSeq G o F v px ++ [treeRank G o F v px x] := by
      unfold rankSeq
      rw [htcx.2.2, pathRankList_append_singleton G o F v px x _
        (firstPath_spec (G := G) (o := o) (F := F) htcx.1).2.1]
    have hseq_y : rankSeq G o F v y = rankSeq G o F v py ++ [treeRank G o F v py y] := by
      unfold rankSeq
      rw [htcy.2.2, pathRankList_append_singleton G o F v py y _
        (firstPath_spec (G := G) (o := o) (F := F) htcy.1).2.1]
    rw [hseq_x, hseq_y] at hseq
    have hpair := List.append_inj' hseq rfl
    have hpx_dist : G.dist o v ≤ G.dist o px := by
      have := isUpPath_last_dist (firstPath_spec (G := G) (o := o) (F := F) htcx.1).1
        (firstPath_spec (G := G) (o := o) (F := F) htcx.1).2.1
      omega
    have hdx := (isTreeChild_adj_dist htcx).2.1
    have hp_eq : px = py := ih px htcx.1 py htcy.1 (by omega) hpair.1
    subst hp_eq
    have hrank_eq : treeRank G o F v px x = treeRank G o F v px y :=
      (List.cons.inj hpair.2).1
    -- Strict monotonicity of `treeRank` on tree children of `px`!
    by_contra hxy_ne
    have hmono : ∀ a b : V, IsTreeChild G o F v px a → IsTreeChild G o F v px b → a < b →
        treeRank G o F v px a < treeRank G o F v px b := by
      intro a b ha hb hab
      unfold treeRank
      classical
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨?_, ?_⟩
      · intro w hw
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
        exact ⟨hw.1, lt_trans hw.2 hab⟩
      · intro heq
        have ha_adj : G.Adj px a := (isTreeChild_adj_dist ha).1
        have hmem_b : (⟨a, ha_adj⟩ : G.neighborSet px) ∈
            Finset.univ.filter (fun w : G.neighborSet px => IsTreeChild G o F v px w.1 ∧ w.1 < b) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha, hab⟩
        rw [← heq] at hmem_b
        exact lt_irrefl a (Finset.mem_filter.mp hmem_b).2.2
    rcases lt_or_gt_of_ne hxy_ne with hlt | hgt
    · exact absurd hrank_eq (ne_of_lt (hmono x y htcx htcy hlt))
    · exact absurd hrank_eq.symm (ne_of_lt (hmono y x htcy htcx hgt))

/-- **Lemma 2.1 counting bound (`arXiv:2612.33406`)**: At relative depth `n` in `Piece G o F v`,
there are at most `C(n + p, p)` vertices with `rankSum ≤ p`. -/
theorem card_piece_rank_le {V : Type} [LinearOrder V] {G : SimpleGraph V}
    [∀ v : V, Fintype (G.neighborSet v)] (hconn : G.Connected) {o : V} {F : Set V}
    {v : V} (hv : v ∈ F) (n p : ℕ) :
    Set.ncard {x : V | x ∈ Piece G o F v ∧ G.dist o x = G.dist o v + n ∧ rankSum G o F v x ≤ p} ≤
    (n + p).choose p := by
  have hfin : Set.Finite {x : V | x ∈ Piece G o F v ∧ G.dist o x = G.dist o v + n ∧ rankSum G o F v x ≤ p} :=
    (sphere_finite hconn o (G.dist o v + n)).subset (fun _ hx => hx.2.1)
  rw [← card_rankLists n p, Set.ncard_eq_toFinset_card _ hfin]
  refine Finset.card_le_card_of_injOn (rankSeq G o F v) ?_ ?_
  · intro x hx
    rw [Finset.mem_coe, Set.Finite.mem_toFinset] at hx
    rw [Finset.mem_coe, mem_rankLists_iff]
    refine ⟨?_, hx.2.2⟩
    unfold rankSeq
    rw [pathRankList_length, firstPath_length hx.1, hx.2.1]
    omega
  · intro x hx y hy hseq
    rw [Finset.mem_coe, Set.Finite.mem_toFinset] at hx hy
    exact rankSeq_injective_on_piece hv x hx.1 y hy.1 hseq

/-! ### Equation (3.1): Preliminary uniform polynomial sphere and ball bounds -/

/-- **Equation (3.1) (`arXiv:2612.33406`)**: `|S(o, t)| ≤ C(t + 2d, 2d)` and
`|B(o, r)| ≤ C(r + 2d + 1, 2d + 1)`. -/
theorem lly_rough_sphere_and_ball_bounds_proof (d : ℕ) (hd : 2 ≤ d)
    {V : Type} (G : SimpleGraph V) [∀ v : V, Fintype (G.neighborSet v)]
    (hconn : G.Connected)
    (hdeg : ∀ v : V, Fintype.card (G.neighborSet v) ≤ d)
    (hcurv : HasNonnegLLY G) (o : V) :
    (∀ t : ℕ, Set.Finite {x : V | G.dist o x = t} ∧
      Set.ncard {x : V | G.dist o x = t} ≤ (t + 2 * d).choose (2 * d)) ∧
    (∀ r : ℕ, Set.Finite {x : V | G.dist o x ≤ r} ∧
      Set.ncard {x : V | G.dist o x ≤ r} ≤ (r + 2 * d + 1).choose (2 * d + 1)) := by
  have hsphere : ∀ t : ℕ, Set.Finite {x : V | G.dist o x = t} ∧
      Set.ncard {x : V | G.dist o x = t} ≤ (t + 2 * d).choose (2 * d) := by
    intro t
    refine ⟨sphere_finite hconn o t, ?_⟩
    by_cases htriv : ∀ x : V, x = o
    · cases t with
      | zero =>
        have heq : {x : V | G.dist o x = 0} = {o} := by
          ext x; simp [htriv x]
        rw [heq, Set.ncard_singleton]
        exact Nat.choose_pos (by omega)
      | succ m =>
        have heq : {x : V | G.dist o x = m + 1} = ∅ := by
          ext x; simp [htriv x]
        rw [heq, Set.ncard_empty]
        exact Nat.zero_le _
    · push Not at htriv
      obtain ⟨w₀, hw₀⟩ := htriv
      have hpos : ∀ u : V, 0 < Fintype.card (G.neighborSet u) := by
        intro u
        have hne_u : ∃ w : V, w ≠ u := by
          by_cases hu : u = o
          · exact ⟨w₀, by rwa [hu]⟩
          · exact ⟨o, Ne.symm hu⟩
        obtain ⟨w, hwu⟩ := hne_u
        obtain ⟨p, hp⟩ := (hconn u w).exists_walk_length_eq_dist
        cases p with
        | nil => exact (hwu rfl).elim
        | @cons _ z _ huz _ => exact card_neighborSet_pos_of_adj huz
      let _ : LinearOrder V := arbLinearOrder V
      have hF : IsParentClosed G o Set.univ := fun _ _ _ _ _ => Set.mem_univ _
      have hall_piece : ∀ x : V, x ∈ Piece G o Set.univ o := by
        suffices h : ∀ k : ℕ, ∀ x : V, G.dist o x = k → x ∈ Piece G o Set.univ o from
          fun x => h (G.dist o x) x rfl
        intro k
        induction k with
        | zero =>
          intro x hx
          have hxo : x = o := ((dist_eq_zero_iff_of_conn hconn).mp hx).symm
          rw [hxo]; exact root_mem_piece (Set.mem_univ o)
        | succ m ih =>
          intro x hx
          obtain ⟨z, hxz, hz⟩ := exists_parent_of_dist_pos hconn o (x := x) (by omega)
          exact piece_closed_under_children (ih z (by omega)) (Set.mem_univ x) hxz.symm (by omega)
      have hLo : graphLaplacian G (loweredDist G o Set.univ) o = 1 := by
        rw [graphLaplacian_loweredDist hconn o hF (Set.mem_univ o)]
        have hpar0 : parentCount G o o = 0 := by
          unfold parentCount; classical
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro z _; rw [G.dist_self]; omega
        have hhor0 : horizCountOut G o Set.univ o = 0 := by
          unfold horizCountOut
          rw [Finset.card_eq_zero]
          ext z
          simp
        have hchi : childCountIn G o Set.univ o = Fintype.card (G.neighborSet o) := by
          unfold childCountIn
          rw [← Finset.card_univ]
          congr 1
          ext z
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_univ, and_true, iff_true]
          rw [G.dist_self, zero_add]
          exact dist_of_adj hconn z.2
        rw [hpar0, hhor0, hchi]
        have hDo_pos : (0 : ℝ) < (Fintype.card (G.neighborSet o) : ℝ) := by exact_mod_cast hpos o
        simp only [Nat.cast_zero, sub_zero]
        exact div_self (ne_of_gt hDo_pos)
      have hq_le : ∀ x : V, rankSum G o Set.univ o x ≤ 2 * d := by
        intro x
        have hrank := rank_inequality hconn d (by omega) hdeg hcurv hF (Set.mem_univ o) hpos x
          (hall_piece x)
        rw [hLo] at hrank
        have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
        have h1 : (rankSum G o Set.univ o x : ℝ) / (d : ℝ) ≤ 2 := by linarith
        have h2 : (rankSum G o Set.univ o x : ℝ) ≤ 2 * (d : ℝ) := (div_le_iff₀ hd_pos).mp h1
        exact_mod_cast h2
      have hsub : {x : V | G.dist o x = t} ⊆
          {x : V | x ∈ Piece G o Set.univ o ∧ G.dist o x = G.dist o o + t ∧
            rankSum G o Set.univ o x ≤ 2 * d} := by
        intro x hx
        rw [Set.mem_ofPred_eq] at hx ⊢
        refine ⟨hall_piece x, ?_, hq_le x⟩
        rw [G.dist_self, zero_add]; exact hx
      have hfin_big : Set.Finite {x : V | x ∈ Piece G o Set.univ o ∧
          G.dist o x = G.dist o o + t ∧ rankSum G o Set.univ o x ≤ 2 * d} :=
        (sphere_finite hconn o (G.dist o o + t)).subset (fun _ h => h.2.1)
      exact le_trans (Set.ncard_le_ncard hsub hfin_big)
        (card_piece_rank_le hconn (Set.mem_univ o) t (2 * d))
  refine ⟨hsphere, fun r => ⟨ball_finite hconn o r, ?_⟩⟩
  induction r with
  | zero =>
    have heq : {x : V | G.dist o x ≤ 0} = {x : V | G.dist o x = 0} := by
      ext x; simp
    rw [heq]
    have h0 := (hsphere 0).2
    simpa using h0
  | succ m ih =>
    have hunion : {x : V | G.dist o x ≤ m + 1} =
        {x : V | G.dist o x ≤ m} ∪ {x : V | G.dist o x = m + 1} := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_union]; omega
    rw [hunion]
    have hle := Set.ncard_union_le {x : V | G.dist o x ≤ m} {x : V | G.dist o x = m + 1}
    have hs := (hsphere (m + 1)).2
    have hchoose : (m + 2 * d + 1).choose (2 * d + 1) + (m + 1 + 2 * d).choose (2 * d) =
        (m + 1 + 2 * d + 1).choose (2 * d + 1) := by
      have h1 : m + 1 + 2 * d = m + 2 * d + 1 := by omega
      rw [h1, add_comm]
      exact (Nat.choose_succ_succ (m + 2 * d + 1) (2 * d)).symm
    omega

end

end LLYCurvatureGrowth
