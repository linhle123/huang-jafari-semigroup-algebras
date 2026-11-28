import HuangJafari.Statement

open scoped BigOperators NNRat

namespace HuangJafari

/-- Integer-scaled formulation of Huang–Jafari Question 2 over additive submonoids of `ℕ`. -/
def FlatRectangleNonSingularNat : Prop :=
  FlatRectangleNonSingularOn ℕ

/-! ### Machine-Checked Well-Posedness & Scaling Equivalence Theorems -/

/-- Every minimal monomial forces `2 ≤ β_i` in any rectangle structure. -/
theorem two_le_beta_of_isRectangle {M : Type*} [AddCommMonoid M] [IsCancelAdd M] {n : ℕ}
    {S S' : AddSubmonoid M} {s : Fin n → M} {β : Fin n → ℕ}
    (hs : IsMinimalEnumeration S S' s) (hrect : IsRectangle S S' s β) (i : Fin n) :
    2 ≤ β i := by
  have hmem_i : IsMinimalApery S S' (s i) := by
    change s i ∈ minimalAperySet S S'
    rw [← hs.2]
    exact Set.mem_range_self i
  have hs_in_S' : ∀ j : Fin n, s j ∈ S' := fun j ↦ by
    have hj : IsMinimalApery S S' (s j) := by
      change s j ∈ minimalAperySet S S'
      rw [← hs.2]
      exact Set.mem_range_self j
    exact hj.1.1
  rcases hrect.1 (s i) hmem_i.1 with ⟨ℓ, ⟨hℓbox, hℓsum⟩, _⟩
  have hltβ : ℓ i < β i := hℓbox i
  suffices h1 : 1 ≤ ℓ i by omega
  by_contra hlt
  have hℓi : ℓ i = 0 := by omega
  have hex : ∃ j₀ : Fin n, ℓ j₀ ≠ 0 := by
    by_contra hall
    have hall0 : ∀ j : Fin n, ℓ j = 0 := fun j ↦ by
      by_contra hj
      exact hall ⟨j, hj⟩
    have hzero : (∑ j : Fin n, ℓ j • s j) = 0 := by
      simp [hall0]
    exact hmem_i.2.1 (hℓsum ▸ hzero)
  rcases hex with ⟨j₀, hj₀ne⟩
  have hj₀_ne_i : j₀ ≠ i := fun h ↦ hj₀ne (h ▸ hℓi)
  let ℓ' : Fin n → ℕ := Function.update ℓ j₀ (ℓ j₀ - 1)
  have hp₁ : s j₀ ∈ S' := hs_in_S' j₀
  have hp₂ : (∑ j : Fin n, ℓ' j • s j) ∈ S' :=
    S'.sum_mem fun j _ ↦ S'.nsmul_mem (hs_in_S' j) (ℓ' j)
  have hsplit : s j₀ + (∑ j : Fin n, ℓ' j • s j) = s i := by
    rw [← hℓsum]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
    conv_rhs => rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
    have hsum_eq :
        ∑ x ∈ Finset.univ.erase j₀, ℓ' x • s x = ∑ x ∈ Finset.univ.erase j₀, ℓ x • s x := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hxne : x ≠ j₀ := Finset.ne_of_mem_erase hx
      simp [ℓ', hxne]
    rw [hsum_eq, ← add_assoc]
    congr 1
    simp only [ℓ', Function.update_self]
    have hk : 1 + (ℓ j₀ - 1) = ℓ j₀ := by omega
    calc
      s j₀ + (ℓ j₀ - 1) • s j₀ = 1 • s j₀ + (ℓ j₀ - 1) • s j₀ := by simp
      _ = (1 + (ℓ j₀ - 1)) • s j₀ := (add_nsmul (s j₀) 1 (ℓ j₀ - 1)).symm
      _ = ℓ j₀ • s j₀ := by rw [hk]
  rcases hmem_i.2.2 (s j₀) hp₁ (∑ j : Fin n, ℓ' j • s j) hp₂ hsplit with heq | heq
  · exact hj₀_ne_i (hs.1 heq)
  · have hj₀_min : IsMinimalApery S S' (s j₀) := by
      change s j₀ ∈ minimalAperySet S S'
      rw [← hs.2]
      exact Set.mem_range_self j₀
    have h0 : s j₀ + s i = 0 + s i := by
      calc
        s j₀ + s i = s j₀ + ∑ j : Fin n, ℓ' j • s j := by rw [heq]
        _ = s i := hsplit
        _ = 0 + s i := (zero_add (s i)).symm
    exact hj₀_min.2.1 (add_right_cancel h0)

/-- Existence and uniqueness of the canonical rectangle factorization `(t, B)` (including automatic
vanishing of the diagonal `B i i = 0`) for any flat rectangular numerical semigroup algebra. -/
theorem existsUnique_rectangleFactorization {M : Type*} [AddCommMonoid M] [IsCancelAdd M] {n : ℕ}
    {S S' : AddSubmonoid M} {s : Fin n → M} {β : Fin n → ℕ}
    (hflat : IsFlatAlg S S') (hs : IsMinimalEnumeration S S' s) (hrect : IsRectangle S S' s β) :
    ∃! p : (Fin n → M) × (Fin n → Fin n → ℕ),
      IsRectangleFactorization S s β p.1 p.2 := by
  have hs_in_S' : ∀ j : Fin n, s j ∈ S' := fun j ↦ by
    have hj : IsMinimalApery S S' (s j) := by
      change s j ∈ minimalAperySet S S'
      rw [← hs.2]
      exact Set.mem_range_self j
    exact hj.1.1
  have hβ2 : ∀ j : Fin n, 2 ≤ β j := two_le_beta_of_isRectangle hs hrect
  have hrow : ∀ i : Fin n, ∃! q : M × (Fin n → ℕ),
      q.1 ∈ S ∧ InBox β q.2 ∧ q.2 i = 0 ∧ β i • s i = q.1 + ∑ j : Fin n, q.2 j • s j := by
    intro i
    have hβs : β i • s i ∈ S' := S'.nsmul_mem (hs_in_S' i) (β i)
    rcases hflat.2 (β i • s i) hβs with ⟨⟨ti, wi⟩, ⟨hti, hwi, htiwi⟩, huniq_flat⟩
    rcases hrect.1 wi hwi with ⟨bi, ⟨hbibox, hbisum⟩, huniq_rect⟩
    have hbii : bi i = 0 := by
      by_contra hne
      have hbi_lt : bi i < β i := hbibox i
      let ℓ₁ : Fin n → ℕ := fun j ↦ if j = i then β i - bi i else 0
      have hℓ₁box : InBox β ℓ₁ := fun j ↦ by
        by_cases hj : j = i
        · subst hj; simp [ℓ₁]; omega
        · have := hβ2 j; simp [ℓ₁, hj]; omega
      have hℓ₁sum : (∑ j : Fin n, ℓ₁ j • s j) = (β i - bi i) • s i := by
        simp [ℓ₁]
      have hap₁ : IsApery S S' ((β i - bi i) • s i) := by
        rw [← hℓ₁sum]
        exact hrect.2 ℓ₁ hℓ₁box
      let ℓ₂ : Fin n → ℕ := fun j ↦ if j = i then 0 else bi j
      have hℓ₂box : InBox β ℓ₂ := fun j ↦ by
        by_cases hj : j = i
        · subst hj; have := hβ2 j; simp [ℓ₂]; omega
        · simp [ℓ₂, hj, hbibox j]
      have hℓ₂_in_S' : (∑ j : Fin n, ℓ₂ j • s j) ∈ S' :=
        S'.sum_mem fun j _ ↦ S'.nsmul_mem (hs_in_S' j) (ℓ₂ j)
      have hsum_split : bi i • s i + (∑ j : Fin n, ℓ₂ j • s j) = wi := by
        have h1 : (∑ j : Fin n, ℓ₂ j • s j) = ∑ j ∈ Finset.univ.erase i, bi j • s j := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
          have hi0 : ℓ₂ i • s i = 0 := by simp [ℓ₂]
          rw [hi0, zero_add]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          simp [ℓ₂, Finset.ne_of_mem_erase hj]
        rw [h1, Finset.add_sum_erase _ (fun j ↦ bi j • s j) (Finset.mem_univ i), hbisum]
      have hcancel :
          bi i • s i + (ti + ∑ j : Fin n, ℓ₂ j • s j) = bi i • s i + (β i - bi i) • s i := by
        calc
          bi i • s i + (ti + ∑ j : Fin n, ℓ₂ j • s j)
              = ti + (bi i • s i + ∑ j : Fin n, ℓ₂ j • s j) := by ac_rfl
          _ = ti + wi := by rw [hsum_split]
          _ = β i • s i := htiwi
          _ = (bi i + (β i - bi i)) • s i := by congr 1; omega
          _ = bi i • s i + (β i - bi i) • s i := add_nsmul (s i) (bi i) (β i - bi i)
      have hrel : ti + (∑ j : Fin n, ℓ₂ j • s j) = (β i - bi i) • s i :=
        add_left_cancel hcancel
      have hti0 : ti = 0 := hap₁.2 ti hti (∑ j : Fin n, ℓ₂ j • s j) hℓ₂_in_S' hrel
      have hℓ₂sum : (∑ j : Fin n, ℓ₂ j • s j) = (β i - bi i) • s i := by
        simpa [hti0] using hrel
      rcases hrect.1 ((β i - bi i) • s i) hap₁ with ⟨_, _, huniq₁⟩
      have hℓ_eq : ℓ₂ = ℓ₁ :=
        (huniq₁ ℓ₂ ⟨hℓ₂box, hℓ₂sum⟩).trans (huniq₁ ℓ₁ ⟨hℓ₁box, hℓ₁sum⟩).symm
      have hi_eq := congr_fun hℓ_eq i
      simp [ℓ₁, ℓ₂] at hi_eq
      omega
    refine ⟨(ti, bi), ⟨hti, hbibox, hbii, ?_⟩, ?_⟩
    · rw [hbisum, htiwi]
    · rintro ⟨t', b'⟩ ⟨ht', hb'box, _, hb'eq⟩
      have hw' : IsApery S S' (∑ j : Fin n, b' j • s j) := hrect.2 b' hb'box
      have hpair_eq : (t', ∑ j : Fin n, b' j • s j) = (ti, wi) :=
        huniq_flat (t', ∑ j : Fin n, b' j • s j) ⟨ht', hw', hb'eq.symm⟩
      have ht_eq : t' = ti := Prod.mk.inj hpair_eq |>.1
      have hw_eq : (∑ j : Fin n, b' j • s j) = wi := Prod.mk.inj hpair_eq |>.2
      have hb_eq : b' = bi := huniq_rect b' ⟨hb'box, hw_eq⟩
      exact Prod.ext ht_eq hb_eq
  refine ⟨(fun i ↦ (Classical.choose (hrow i)).1, fun i ↦ (Classical.choose (hrow i)).2), ?_, ?_⟩
  · intro i
    exact (Classical.choose_spec (hrow i)).1
  · rintro ⟨t', B'⟩ hfact
    refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ funext fun j ↦ ?_)
    · have hspec := (Classical.choose_spec (hrow i)).2 (t' i, B' i) (hfact i)
      exact Prod.mk.inj hspec |>.1
    · have hspec := (Classical.choose_spec (hrow i)).2 (t' i, B' i) (hfact i)
      exact congr_fun (Prod.mk.inj hspec |>.2) j

section ScalingEquivalence

private lemma map_closure_eq {M N : Type*} [AddCommMonoid M] [AddCommMonoid N]
    (f : M →+ N) (A : Set M) :
    (AddSubmonoid.closure A).map f = AddSubmonoid.closure (f '' A) := by
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    have hle : AddSubmonoid.closure A ≤ (AddSubmonoid.closure (f '' A)).comap f :=
      AddSubmonoid.closure_le.mpr fun a ha ↦ AddSubmonoid.subset_closure ⟨a, ha, rfl⟩
    exact hle hx
  · apply AddSubmonoid.closure_le.mpr
    intro y hy
    rcases hy with ⟨a, ha, rfl⟩
    exact ⟨a, AddSubmonoid.subset_closure ha, rfl⟩

private lemma isApery_map_iff {M N : Type*} [AddCommMonoid M] [AddCommMonoid N]
    {f : M →+ N} (hf : Function.Injective f) (S S' : AddSubmonoid M) (w : M) :
    IsApery (S.map f) (S'.map f) (f w) ↔ IsApery S S' w := by
  constructor
  · rintro ⟨hw, hap⟩
    refine ⟨?_, fun s₁ hs₁ s₂ hs₂ hsum ↦ ?_⟩
    · rcases hw with ⟨w', hw', hfw⟩
      exact hf hfw ▸ hw'
    · have h0 : f s₁ = 0 :=
        hap (f s₁) ⟨s₁, hs₁, rfl⟩ (f s₂) ⟨s₂, hs₂, rfl⟩ (by rw [← map_add, hsum])
      exact hf (by simpa using h0)
  · rintro ⟨hw, hap⟩
    refine ⟨⟨w, hw, rfl⟩, ?_⟩
    rintro _ ⟨s₁, hs₁, rfl⟩ _ ⟨s₂, hs₂, rfl⟩ hsum
    have hsum' : s₁ + s₂ = w := hf (by simpa [map_add] using hsum)
    simp [hap s₁ hs₁ s₂ hs₂ hsum']

private lemma isMinimalApery_map_iff {M N : Type*} [AddCommMonoid M] [AddCommMonoid N]
    {f : M →+ N} (hf : Function.Injective f) (S S' : AddSubmonoid M) (x : M) :
    IsMinimalApery (S.map f) (S'.map f) (f x) ↔ IsMinimalApery S S' x := by
  constructor
  · rintro ⟨hap, hne, hmin⟩
    refine ⟨(isApery_map_iff hf S S' x).mp hap, fun hx0 ↦ hne (by simp [hx0]), ?_⟩
    intro p₁ hp₁ p₂ hp₂ hsum
    rcases hmin (f p₁) ⟨p₁, hp₁, rfl⟩ (f p₂) ⟨p₂, hp₂, rfl⟩ (by rw [← map_add, hsum]) with h | h
    · exact Or.inl (hf h)
    · exact Or.inr (hf h)
  · rintro ⟨hap, hne, hmin⟩
    refine ⟨(isApery_map_iff hf S S' x).mpr hap, fun hfx ↦ hne (hf (by simpa using hfx)), ?_⟩
    rintro _ ⟨p₁, hp₁, rfl⟩ _ ⟨p₂, hp₂, rfl⟩ hsum
    rcases hmin p₁ hp₁ p₂ hp₂ (hf (by simpa [map_add] using hsum)) with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl

private lemma isFlatAlg_map_iff {M N : Type*} [AddCommMonoid M] [AddCommMonoid N]
    {f : M →+ N} (hf : Function.Injective f) (S S' : AddSubmonoid M) :
    IsFlatAlg (S.map f) (S'.map f) ↔ IsFlatAlg S S' := by
  constructor
  · rintro ⟨hle, huniq⟩
    refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · rcases hle ⟨x, hx, rfl⟩ with ⟨y, hy, hfy⟩
      exact hf hfy ▸ hy
    · rcases huniq (f x) ⟨x, hx, rfl⟩ with ⟨⟨tN, wN⟩, ⟨⟨s₀, hs₀, rfl⟩, hwN, hsumN⟩, huniqN⟩
      rcases hwN.1 with ⟨w, hw', rfl⟩
      have hw : IsApery S S' w := (isApery_map_iff hf S S' w).mp hwN
      have hsum : s₀ + w = x := hf (by simpa [map_add] using hsumN)
      refine ⟨(s₀, w), ⟨hs₀, hw, hsum⟩, ?_⟩
      rintro ⟨s₀', w'⟩ ⟨hs₀', hw', hsum'⟩
      have hN := huniqN (f s₀', f w')
        ⟨⟨s₀', hs₀', rfl⟩, (isApery_map_iff hf S S' w').mpr hw', by rw [← map_add, hsum']⟩
      exact Prod.ext (hf (Prod.mk.inj hN |>.1)) (hf (Prod.mk.inj hN |>.2))
  · rintro ⟨hle, huniq⟩
    refine ⟨?_, ?_⟩
    · intro y hy
      rcases hy with ⟨x, hx, rfl⟩
      exact ⟨x, hle hx, rfl⟩
    rintro _ ⟨x, hx, rfl⟩
    rcases huniq x hx with ⟨⟨s₀, w⟩, ⟨hs₀, hw, hsum⟩, huniqM⟩
    refine ⟨(f s₀, f w),
      ⟨⟨s₀, hs₀, rfl⟩, (isApery_map_iff hf S S' w).mpr hw, by rw [← map_add, hsum]⟩, ?_⟩
    rintro ⟨tN, wN⟩ ⟨⟨s₀', hs₀', rfl⟩, hwN, hsumN⟩
    rcases hwN.1 with ⟨w', _, rfl⟩
    have hw' : IsApery S S' w' := (isApery_map_iff hf S S' w').mp hwN
    have hM := huniqM (s₀', w') ⟨hs₀', hw', hf (by simpa [map_add] using hsumN)⟩
    exact Prod.ext (congrArg f (Prod.mk.inj hM |>.1)) (congrArg f (Prod.mk.inj hM |>.2))

private lemma isMinimalEnumeration_map_iff {M N : Type*} [AddCommMonoid M] [AddCommMonoid N]
    {n : ℕ} {f : M →+ N} (hf : Function.Injective f) (S S' : AddSubmonoid M) (s : Fin n → M) :
    IsMinimalEnumeration (S.map f) (S'.map f) (f ∘ s) ↔ IsMinimalEnumeration S S' s := by
  constructor
  · rintro ⟨hinj, hrange⟩
    refine ⟨fun i j hij ↦ hinj (congrArg f hij), ?_⟩
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      have hfi : (f ∘ s) i ∈ Set.range (f ∘ s) := ⟨i, rfl⟩
      rw [hrange] at hfi
      exact (isMinimalApery_map_iff hf S S' (s i)).mp hfi
    · intro hx
      have hfx : f x ∈ Set.range (f ∘ s) := by
        rw [hrange]
        exact (isMinimalApery_map_iff hf S S' x).mpr hx
      rcases hfx with ⟨i, hi⟩
      exact ⟨i, hf hi⟩
  · rintro ⟨hinj, hrange⟩
    refine ⟨hf.comp hinj, ?_⟩
    ext y
    constructor
    · rintro ⟨i, rfl⟩
      have hsi : IsMinimalApery S S' (s i) := by
        change s i ∈ minimalAperySet S S'
        rw [← hrange]
        exact ⟨i, rfl⟩
      exact (isMinimalApery_map_iff hf S S' (s i)).mpr hsi
    · intro hy
      rcases hy.1.1 with ⟨x, _, rfl⟩
      have hx : x ∈ minimalAperySet S S' := (isMinimalApery_map_iff hf S S' x).mp hy
      rw [← hrange] at hx
      rcases hx with ⟨i, rfl⟩
      exact ⟨i, rfl⟩

private lemma isRectangle_map_iff {M N : Type*} [AddCommMonoid M] [AddCommMonoid N]
    {n : ℕ} {f : M →+ N} (hf : Function.Injective f)
    (S S' : AddSubmonoid M) (s : Fin n → M) (β : Fin n → ℕ) :
    IsRectangle (S.map f) (S'.map f) (f ∘ s) β ↔ IsRectangle S S' s β := by
  have hmap_sum : ∀ ℓ : Fin n → ℕ, (∑ i : Fin n, ℓ i • (f ∘ s) i) = f (∑ i : Fin n, ℓ i • s i) := by
    intro ℓ
    simp [map_sum, map_nsmul]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun w hw ↦ ?_, fun ℓ hℓ ↦ ?_⟩
    · rcases h1 (f w) ((isApery_map_iff hf S S' w).mpr hw) with ⟨ℓ, ⟨hℓbox, hℓsum⟩, huniq⟩
      refine ⟨ℓ, ⟨hℓbox, hf (by simpa [hmap_sum] using hℓsum)⟩, fun ℓ' ⟨hℓ'box, hℓ'sum⟩ ↦ ?_⟩
      exact huniq ℓ' ⟨hℓ'box, by rw [hmap_sum, hℓ'sum]⟩
    · exact (isApery_map_iff hf S S' _).mp (by simpa [hmap_sum] using h2 ℓ hℓ)
  · rintro ⟨h1, h2⟩
    refine ⟨fun y hy ↦ ?_, fun ℓ hℓ ↦ ?_⟩
    · rcases hy.1 with ⟨w, _, rfl⟩
      rcases h1 w ((isApery_map_iff hf S S' w).mp hy) with ⟨ℓ, ⟨hℓbox, hℓsum⟩, huniq⟩
      refine ⟨ℓ, ⟨hℓbox, by rw [hmap_sum, hℓsum]⟩, fun ℓ' ⟨hℓ'box, hℓ'sum⟩ ↦ ?_⟩
      exact huniq ℓ' ⟨hℓ'box, hf (by simpa [hmap_sum] using hℓ'sum)⟩
    · rw [hmap_sum]
      exact (isApery_map_iff hf S S' _).mpr (h2 ℓ hℓ)

private lemma isRectangleFactorization_map_iff {M N : Type*} [AddCommMonoid M] [AddCommMonoid N]
    {n : ℕ} {f : M →+ N} (hf : Function.Injective f)
    (S : AddSubmonoid M) (s : Fin n → M) (β : Fin n → ℕ)
    (t : Fin n → M) (B : Fin n → Fin n → ℕ) :
    IsRectangleFactorization (S.map f) (f ∘ s) β (f ∘ t) B ↔
      IsRectangleFactorization S s β t B := by
  constructor
  · intro h i
    rcases h i with ⟨⟨ti', hti', hfti⟩, hbox, hdiag, heq⟩
    refine ⟨hf hfti ▸ hti', hbox, hdiag, ?_⟩
    apply hf
    simpa [map_add, map_sum, map_nsmul] using heq
  · intro h i
    rcases h i with ⟨hti, hbox, hdiag, heq⟩
    refine ⟨⟨t i, hti, rfl⟩, hbox, hdiag, ?_⟩
    simpa [map_add, map_sum, map_nsmul] using congrArg f heq

/-- Exact equivalence between Huang–Jafari Question 2 over `(ℚ≥0, +)` (`FlatRectangleNonSingular`)
and over `(ℕ, +)` (`FlatRectangleNonSingularNat`) by clearing denominators. -/
theorem flatRectangleNonSingular_iff_nat :
    FlatRectangleNonSingular ↔ FlatRectangleNonSingularNat := by
  constructor
  · intro hQ S S' hS hS' hflat n s β hs hrect t B hfact
    let f : ℕ →+ ℚ≥0 := Nat.castAddMonoidHom ℚ≥0
    have hf : Function.Injective f := Nat.cast_injective
    have hSQ : IsNumericalSemigroup (S.map f) := by
      rcases hS with ⟨G, hGne, hGpos, rfl⟩
      refine ⟨G.image f, hGne.image f, ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_image.mp hx with ⟨g, hg, rfl⟩
        exact Nat.cast_pos.mpr (hGpos g hg)
      · rw [Finset.coe_image, map_closure_eq]
    have hS'Q : IsNumericalSemigroup (S'.map f) := by
      rcases hS' with ⟨G', hG'ne, hG'pos, rfl⟩
      refine ⟨G'.image f, hG'ne.image f, ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_image.mp hx with ⟨g, hg, rfl⟩
        exact Nat.cast_pos.mpr (hG'pos g hg)
      · rw [Finset.coe_image, map_closure_eq]
    exact hQ (S.map f) (S'.map f) hSQ hS'Q
      ((isFlatAlg_map_iff hf S S').mpr hflat)
      n (f ∘ s) β
      ((isMinimalEnumeration_map_iff hf S S' s).mpr hs)
      ((isRectangle_map_iff hf S S' s β).mpr hrect)
      (f ∘ t) B
      ((isRectangleFactorization_map_iff hf S s β t B).mpr hfact)
  · intro hN S S' ⟨G, hGne, hGpos, hGcl⟩ ⟨G', hG'ne, hG'pos, hG'cl⟩ hflat n s β hs hrect t B hfact
    let D : ℕ := ∏ q ∈ G ∪ G', q.den
    have hDpos : 0 < D := Finset.prod_pos fun q _ ↦ q.den_pos
    have hDne : (D : ℚ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hDpos)
    let fD : ℕ →+ ℚ≥0 :=
      { toFun := fun k ↦ (k : ℚ≥0) / (D : ℚ≥0)
        map_zero' := by simp
        map_add' := fun a b ↦ by push_cast; exact add_div (a : ℚ≥0) (b : ℚ≥0) (D : ℚ≥0) }
    have hfD : Function.Injective fD := by
      intro a b hab
      have h1 : (a : ℚ≥0) = (b : ℚ≥0) := (div_left_inj' hDne).mp hab
      exact Nat.cast_injective h1
    let scale : ℚ≥0 → ℕ := fun q ↦ q.num * (D / q.den)
    have hscale_eq : ∀ q ∈ G ∪ G', fD (scale q) = q := by
      intro q hq
      have hdvd : q.den ∣ D := Finset.dvd_prod_of_mem (fun x ↦ x.den) hq
      let k : ℕ := D / q.den
      have hmul : q.den * k = D := Nat.mul_div_cancel' hdvd
      have hk_pos : 0 < k := by
        by_contra h0
        have h0' : k = 0 := Nat.eq_zero_of_not_pos h0
        rw [h0', mul_zero] at hmul
        exact Nat.ne_of_gt hDpos hmul.symm
      have hk_ne : (k : ℚ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk_pos)
      change ((q.num * k : ℕ) : ℚ≥0) / (D : ℚ≥0) = q
      rw [← hmul]
      push_cast
      rw [mul_div_mul_right (q.num : ℚ≥0) (q.den : ℚ≥0) hk_ne]
      exact NNRat.num_div_den q
    have hscale_pos : ∀ q ∈ G ∪ G', 0 < q → 0 < scale q := by
      intro q hq hqpos
      have hfq : fD (scale q) = q := hscale_eq q hq
      by_contra h0
      have h0' : scale q = 0 := Nat.eq_zero_of_not_pos h0
      rw [h0', map_zero] at hfq
      exact (ne_of_gt hqpos) hfq.symm
    let GN : Finset ℕ := G.image scale
    let G'N : Finset ℕ := G'.image scale
    let SN : AddSubmonoid ℕ := AddSubmonoid.closure (GN : Set ℕ)
    let S'N : AddSubmonoid ℕ := AddSubmonoid.closure (G'N : Set ℕ)
    have hSN_num : IsNumericalSemigroup SN := by
      refine ⟨GN, hGne.image scale, ?_, rfl⟩
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨q, hq, rfl⟩
      exact hscale_pos q (Finset.mem_union_left G' hq) (hGpos q hq)
    have hS'N_num : IsNumericalSemigroup S'N := by
      refine ⟨G'N, hG'ne.image scale, ?_, rfl⟩
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨q, hq, rfl⟩
      exact hscale_pos q (Finset.mem_union_right G hq) (hG'pos q hq)
    have hSN_map : SN.map fD = S := by
      dsimp [SN, GN]
      rw [Finset.coe_image, map_closure_eq, ← Set.image_comp]
      have himg : (fD ∘ scale) '' (G : Set ℚ≥0) = (G : Set ℚ≥0) := by
        ext x
        constructor
        · rintro ⟨q, hq, rfl⟩
          simpa [Function.comp] using (hscale_eq q (Finset.mem_union_left G' hq)).symm ▸ hq
        · intro hx
          exact ⟨x, hx, hscale_eq x (Finset.mem_union_left G' hx)⟩
      rw [himg, hGcl]
    have hS'N_map : S'N.map fD = S' := by
      dsimp [S'N, G'N]
      rw [Finset.coe_image, map_closure_eq, ← Set.image_comp]
      have himg : (fD ∘ scale) '' (G' : Set ℚ≥0) = (G' : Set ℚ≥0) := by
        ext x
        constructor
        · rintro ⟨q, hq, rfl⟩
          simpa [Function.comp] using (hscale_eq q (Finset.mem_union_right G hq)).symm ▸ hq
        · intro hx
          exact ⟨x, hx, hscale_eq x (Finset.mem_union_right G hx)⟩
      rw [himg, hG'cl]
    subst hSN_map hS'N_map
    have hs_mem : ∀ i : Fin n, ∃ k ∈ S'N, fD k = s i := fun i ↦ by
      have hi : IsMinimalApery (SN.map fD) (S'N.map fD) (s i) := by
        change s i ∈ minimalAperySet (SN.map fD) (S'N.map fD)
        rw [← hs.2]
        exact ⟨i, rfl⟩
      exact hi.1.1
    have ht_mem : ∀ i : Fin n, ∃ k ∈ SN, fD k = t i := fun i ↦ (hfact i).1
    let sN : Fin n → ℕ := fun i ↦ Classical.choose (hs_mem i)
    let tN : Fin n → ℕ := fun i ↦ Classical.choose (ht_mem i)
    have hsN_eq : fD ∘ sN = s := funext fun i ↦ (Classical.choose_spec (hs_mem i)).2
    have htN_eq : fD ∘ tN = t := funext fun i ↦ (Classical.choose_spec (ht_mem i)).2
    rw [← hsN_eq] at hs hrect hfact
    rw [← htN_eq] at hfact
    exact hN SN S'N hSN_num hS'N_num
      ((isFlatAlg_map_iff hfD SN S'N).mp hflat)
      n sN β
      ((isMinimalEnumeration_map_iff hfD SN S'N sN).mp hs)
      ((isRectangle_map_iff hfD SN S'N sN β).mp hrect)
      tN B
      ((isRectangleFactorization_map_iff hfD SN sN β tN B).mp hfact)

end ScalingEquivalence


section ProofOfQuestion2

private def InDiff (S : AddSubmonoid ℕ) (z : ℤ) : Prop :=
  ∃ a ∈ S, ∃ b ∈ S, (a : ℤ) - (b : ℤ) = z

private lemma inDiff_natCast {S : AddSubmonoid ℕ} {x : ℕ} (hx : x ∈ S) : InDiff S x :=
  ⟨x, hx, 0, S.zero_mem, by simp⟩

private lemma inDiff_add {S : AddSubmonoid ℕ} {x y : ℤ} (hx : InDiff S x) (hy : InDiff S y) :
    InDiff S (x + y) := by
  rcases hx with ⟨a₁, ha₁, b₁, hb₁, h₁⟩
  rcases hy with ⟨a₂, ha₂, b₂, hb₂, h₂⟩
  exact ⟨a₁ + a₂, S.add_mem ha₁ ha₂, b₁ + b₂, S.add_mem hb₁ hb₂, by push_cast; omega⟩

private lemma inDiff_zmul (c : ℤ) {S : AddSubmonoid ℕ} {x : ℤ} (hx : InDiff S x) :
    InDiff S (c * x) := by
  rcases hx with ⟨a, ha, b, hb, h⟩
  let p : ℕ := c.toNat
  let q : ℕ := (-c).toNat
  have hc : (p : ℤ) - (q : ℤ) = c := by omega
  refine ⟨p * a + q * b,
    S.add_mem (by simpa [nsmul_eq_mul] using S.nsmul_mem ha p)
      (by simpa [nsmul_eq_mul] using S.nsmul_mem hb q),
    p * b + q * a,
    S.add_mem (by simpa [nsmul_eq_mul] using S.nsmul_mem hb p)
      (by simpa [nsmul_eq_mul] using S.nsmul_mem ha q), ?_⟩
  calc
    ((p * a + q * b : ℕ) : ℤ) - ((p * b + q * a : ℕ) : ℤ)
        = ((p : ℤ) - (q : ℤ)) * ((a : ℤ) - (b : ℤ)) := by push_cast; ring
    _ = c * x := by rw [hc, h]

private lemma exists_list_gcd_diff (S : AddSubmonoid ℕ) :
    ∀ l : List ℕ, l ≠ [] → (∀ g ∈ l, 0 < g) → (∀ g ∈ l, g ∈ S) →
      ∃ d : ℕ, 0 < d ∧ (∀ g ∈ l, d ∣ g) ∧ InDiff S d
  | [], hne, _, _ => False.elim (hne rfl)
  | [g], _, hpos, hS =>
    ⟨g, hpos g (by simp), fun x hx ↦ by simp at hx; rw [hx], inDiff_natCast (hS g (by simp))⟩
  | g :: b :: rest, _, hpos, hS => by
    have hpos' : ∀ x ∈ b :: rest, 0 < x := fun x hx ↦ hpos x (List.mem_cons_of_mem g hx)
    have hS' : ∀ x ∈ b :: rest, x ∈ S := fun x hx ↦ hS x (List.mem_cons_of_mem g hx)
    rcases exists_list_gcd_diff S (b :: rest) (List.cons_ne_nil b rest) hpos' hS' with
      ⟨m, hm_pos, hm_dvd, hm_diff⟩
    let d : ℕ := Nat.gcd g m
    refine ⟨d, Nat.gcd_pos_of_pos_right g hm_pos, ?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact Nat.gcd_dvd_left x m
      · exact dvd_trans (Nat.gcd_dvd_right g m) (hm_dvd x hx')
    · have hg_diff : InDiff S g := inDiff_natCast (hS g (by simp))
      have hbez : (d : ℤ) = Nat.gcdA g m * (g : ℤ) + Nat.gcdB g m * (m : ℤ) := by
        have h1 := Nat.gcd_eq_gcd_ab g m
        dsimp [d]
        linarith
      rw [hbez]
      exact inDiff_add (inDiff_zmul _ hg_diff) (inDiff_zmul _ hm_diff)

private lemma exists_gcd_diff {S : AddSubmonoid ℕ} (hS : IsNumericalSemigroup S) :
    ∃ d : ℕ, 0 < d ∧ (∀ s ∈ S, d ∣ s) ∧ InDiff S d := by
  rcases hS with ⟨G, hGne, hGpos, hGcl⟩
  have hne : G.toList ≠ [] := by
    intro h
    rcases hGne with ⟨x, hx⟩
    have hxL : x ∈ G.toList := Finset.mem_toList.mpr hx
    rw [h] at hxL
    simp at hxL
  have hLpos : ∀ g ∈ G.toList, 0 < g := fun g hg ↦ hGpos g (Finset.mem_toList.mp hg)
  have hLS : ∀ g ∈ G.toList, g ∈ S :=
    fun g hg ↦ hGcl ▸ AddSubmonoid.subset_closure (Finset.mem_toList.mp hg)
  rcases exists_list_gcd_diff S G.toList hne hLpos hLS with ⟨d, hd_pos, hd_L, hd_diff⟩
  let D : AddSubmonoid ℕ :=
    { carrier := { x : ℕ | d ∣ x }
      zero_mem' := dvd_zero d
      add_mem' := fun ha hb ↦ dvd_add ha hb }
  have hle : S ≤ D := by
    rw [← hGcl]
    exact AddSubmonoid.closure_le.mpr fun g hg ↦ hd_L g (Finset.mem_toList.mpr hg)
  exact ⟨d, hd_pos, fun s hs ↦ hle hs, hd_diff⟩

private lemma apery_mod_inj {S S' : AddSubmonoid ℕ} {d : ℕ}
    (hflat : IsFlatAlg S S') (hd_diff : InDiff S d)
    {w₁ w₂ : ℕ} (hw₁ : IsApery S S' w₁) (hw₂ : IsApery S S' w₂)
    (hmod : (w₁ : ZMod d) = (w₂ : ZMod d)) : w₁ = w₂ := by
  have hmodZ : ((w₁ : ℤ) : ZMod d) = ((w₂ : ℤ) : ZMod d) := by exact_mod_cast hmod
  rcases (ZMod.intCast_eq_intCast_iff_dvd_sub (w₁ : ℤ) (w₂ : ℤ) d).mp hmodZ with ⟨k, hk⟩
  have hk_diff : InDiff S ((w₂ : ℤ) - (w₁ : ℤ)) := by
    rw [hk, mul_comm]
    exact inDiff_zmul k hd_diff
  rcases hk_diff with ⟨s₁, hs₁, s₂, hs₂, hs_sub⟩
  have h_eq : s₁ + w₁ = s₂ + w₂ := by omega
  have hx : s₁ + w₁ ∈ S' := S'.add_mem (hflat.1 hs₁) hw₁.1
  rcases hflat.2 (s₁ + w₁) hx with ⟨p, _, hp_uniq⟩
  have hp1 : (s₁, w₁) = p := hp_uniq (s₁, w₁) ⟨hs₁, hw₁, rfl⟩
  have hp2 : (s₂, w₂) = p := hp_uniq (s₂, w₂) ⟨hs₂, hw₂, h_eq.symm⟩
  exact Prod.mk.inj (hp1.trans hp2.symm) |>.2

private lemma apery_mod_surj {S S' : AddSubmonoid ℕ} {d : ℕ} [NeZero d]
    (hd_pos : 0 < d) (hd_dvd : ∀ s ∈ S, d ∣ s) (h1_diff : InDiff S' 1)
    (z : ZMod d) : ∃ w : ℕ, IsApery S S' w ∧ (w : ZMod d) = z := by
  classical
  have hz_diff : InDiff S' (z.val : ℤ) := by
    simpa using inDiff_zmul (z.val : ℤ) h1_diff
  rcases hz_diff with ⟨a, ha, b, hb, hab⟩
  have ha_eq : a = z.val + b := by omega
  let m : ℕ := a + (d - 1) * b
  have hm_S' : m ∈ S' :=
    S'.add_mem ha (by simpa [nsmul_eq_mul] using S'.nsmul_mem hb (d - 1))
  have hm_eq : m = z.val + d * b := by
    have hd1 : 1 + (d - 1) = d := by omega
    calc
      m = z.val + (1 * b + (d - 1) * b) := by simp [m, ha_eq, add_assoc]
      _ = z.val + (1 + (d - 1)) * b := by rw [← add_mul]
      _ = z.val + d * b := by rw [hd1]
  have hm_mod : (m : ZMod d) = z := by
    rw [hm_eq]
    push_cast
    simp
  have hex : ∃ k : ℕ, k ∈ S' ∧ (k : ZMod d) = z := ⟨m, hm_S', hm_mod⟩
  let w : ℕ := Nat.find hex
  have hw_S' : w ∈ S' := (Nat.find_spec hex).1
  have hw_mod : (w : ZMod d) = z := (Nat.find_spec hex).2
  refine ⟨w, ⟨hw_S', fun s₁ hs₁ s₂ hs₂ hsum ↦ ?_⟩, hw_mod⟩
  by_contra hs₁_ne
  have hs₂_lt : s₂ < w := by omega
  have hs₁_zero_mod : (s₁ : ZMod d) = 0 :=
    (ZMod.natCast_eq_zero_iff s₁ d).mpr (hd_dvd s₁ hs₁)
  have hs₂_mod : (s₂ : ZMod d) = z := by
    calc
      (s₂ : ZMod d) = (s₁ : ZMod d) + (s₂ : ZMod d) := by rw [hs₁_zero_mod, zero_add]
      _ = ((s₁ + s₂ : ℕ) : ZMod d) := by push_cast; rfl
      _ = (w : ZMod d) := by rw [hsum]
      _ = z := hw_mod
  exact Nat.find_min hex hs₂_lt ⟨hs₂, hs₂_mod⟩

private lemma box_mod_bijective {S S' : AddSubmonoid ℕ} {d n : ℕ} [NeZero d]
    (hd_pos : 0 < d) (hd_dvd : ∀ x ∈ S, d ∣ x) (hd_diff : InDiff S d) (h1_diff : InDiff S' 1)
    (hflat : IsFlatAlg S S') {s : Fin n → ℕ} {β : Fin n → ℕ} (hrect : IsRectangle S S' s β) :
    Function.Bijective
      (fun c : (∀ i : Fin n, Fin (β i)) ↦ ∑ i : Fin n, (c i : ℕ) • (s i : ZMod d)) := by
  let φ : (∀ i : Fin n, Fin (β i)) → ZMod d :=
    fun c ↦ ∑ i : Fin n, (c i : ℕ) • (s i : ZMod d)
  have hcast : ∀ ℓ : Fin n → ℕ,
      ((∑ i : Fin n, ℓ i • s i : ℕ) : ZMod d) = ∑ i : Fin n, ℓ i • (s i : ZMod d) := by
    intro ℓ
    push_cast
    simp [nsmul_eq_mul]
  refine ⟨?_, ?_⟩
  · intro c₁ c₂ hφeq
    let ℓ₁ : Fin n → ℕ := fun i ↦ (c₁ i : ℕ)
    let ℓ₂ : Fin n → ℕ := fun i ↦ (c₂ i : ℕ)
    have hbox₁ : InBox β ℓ₁ := fun i ↦ (c₁ i).isLt
    have hbox₂ : InBox β ℓ₂ := fun i ↦ (c₂ i).isLt
    have hap₁ : IsApery S S' (∑ i : Fin n, ℓ₁ i • s i) := hrect.2 ℓ₁ hbox₁
    have hap₂ : IsApery S S' (∑ i : Fin n, ℓ₂ i • s i) := hrect.2 ℓ₂ hbox₂
    have hmod : ((∑ i : Fin n, ℓ₁ i • s i : ℕ) : ZMod d) =
        ((∑ i : Fin n, ℓ₂ i • s i : ℕ) : ZMod d) := by
      rw [hcast ℓ₁, hcast ℓ₂]
      exact hφeq
    have hw_eq : (∑ i : Fin n, ℓ₁ i • s i) = ∑ i : Fin n, ℓ₂ i • s i :=
      apery_mod_inj hflat hd_diff hap₁ hap₂ hmod
    rcases hrect.1 (∑ i : Fin n, ℓ₁ i • s i) hap₁ with ⟨_, _, huniq⟩
    have hℓ_eq : ℓ₁ = ℓ₂ :=
      (huniq ℓ₁ ⟨hbox₁, rfl⟩).trans (huniq ℓ₂ ⟨hbox₂, hw_eq.symm⟩).symm
    funext i
    exact Fin.ext (congr_fun hℓ_eq i)
  · intro z
    rcases apery_mod_surj hd_pos hd_dvd h1_diff z with ⟨w, hw_ap, hw_mod⟩
    rcases hrect.1 w hw_ap with ⟨ℓ, ⟨hℓbox, hℓsum⟩, _⟩
    refine ⟨fun i ↦ ⟨ℓ i, hℓbox i⟩, ?_⟩
    dsimp [φ]
    rw [← hcast ℓ, hℓsum, hw_mod]

private lemma cyclic_hajos_step {d n : ℕ} [NeZero d] (hd_pos : 0 < d)
    {β : Fin n → ℕ} (hβ2 : ∀ i : Fin n, 2 ≤ β i)
    {g : Fin n → ZMod d}
    (hφ_bij : Function.Bijective (fun c : (∀ i : Fin n, Fin (β i)) ↦ ∑ i : Fin n, (c i : ℕ) • g i))
    (J : Finset (Fin n)) (hJ_lt : J.card < n)
    (H : AddSubgroup (ZMod d))
    (hHJ : ∀ x : ZMod d, x ∈ H ↔
      ∃ c : (∀ i : Fin n, Fin (β i)), (∀ i ∉ J, (c i : ℕ) = 0) ∧
        (∑ i : Fin n, (c i : ℕ) • g i) = x) :
    ∃ (j : Fin n) (H' : AddSubgroup (ZMod d)),
      j ∉ J ∧ β j • g j ∈ H ∧
      (∀ x : ZMod d, x ∈ H' ↔
        ∃ c : (∀ i : Fin n, Fin (β i)), (∀ i ∉ insert j J, (c i : ℕ) = 0) ∧
          (∑ i : Fin n, (c i : ℕ) • g i) = x) := by
  classical
  have hβ0 : ∀ i : Fin n, 0 < β i := fun i ↦ by have := hβ2 i; omega
  let φ : (∀ i : Fin n, Fin (β i)) → ZMod d := fun c ↦ ∑ i : Fin n, (c i : ℕ) • g i
  have hex_out : ∃ i₀ : Fin n, i₀ ∉ J := by
    by_contra hall
    have hJ_univ : J = Finset.univ := by
      ext i
      simp only [Finset.mem_univ, iff_true]
      by_contra hi
      exact hall ⟨i, hi⟩
    rw [hJ_univ, Finset.card_univ, Fintype.card_fin] at hJ_lt
    omega
  rcases hex_out with ⟨i₀, hi₀_not_J⟩
  let e₀ : ∀ i : Fin n, Fin (β i) :=
    fun i ↦ if i = i₀ then ⟨1, by have := hβ2 i; omega⟩ else ⟨0, hβ0 i⟩
  have he₀_not_H : φ e₀ ∉ H := by
    intro hmem
    rcases (hHJ (φ e₀)).mp hmem with ⟨c, hc0, hceq⟩
    have hc_eq : c = e₀ := hφ_bij.1 hceq
    have hci₀ : (c i₀ : ℕ) = 0 := hc0 i₀ hi₀_not_J
    rw [hc_eq] at hci₀
    simp [e₀] at hci₀
  have h1_not_H : (1 : ZMod d) ∉ H := by
    intro h1
    apply he₀_not_H
    have hall : ∀ x : ZMod d, x ∈ H := fun x ↦ by
      simpa [ZMod.natCast_zmod_val] using H.nsmul_mem h1 x.val
    exact hall (φ e₀)
  have hex_k : ∃ m : ℕ, 0 < m ∧ (m : ZMod d) ∈ H :=
    ⟨d, hd_pos, by simp⟩
  let k : ℕ := Nat.find hex_k
  have hk_pos : 0 < k := (Nat.find_spec hex_k).1
  have hk_mem : (k : ZMod d) ∈ H := (Nat.find_spec hex_k).2
  have hk_iff : ∀ m : ℕ, (m : ZMod d) ∈ H ↔ k ∣ m := by
    intro m
    constructor
    · intro hm
      let r : ℕ := m % k
      have hr_lt : r < k := Nat.mod_lt m hk_pos
      have hdiv : (m / k) • (k : ZMod d) + (r : ZMod d) = (m : ZMod d) := by
        have h1 : k * (m / k) + r = m := Nat.div_add_mod m k
        calc
          (m / k) • (k : ZMod d) + (r : ZMod d)
              = (((m / k) * k + r : ℕ) : ZMod d) := by push_cast; simp [nsmul_eq_mul]
          _ = ((k * (m / k) + r : ℕ) : ZMod d) := by rw [mul_comm]
          _ = (m : ZMod d) := by rw [h1]
      have hr_mem : (r : ZMod d) ∈ H := by
        have hsub : (m : ZMod d) - (m / k) • (k : ZMod d) ∈ H :=
          H.sub_mem hm (H.nsmul_mem hk_mem (m / k))
        have heq : (r : ZMod d) = (m : ZMod d) - (m / k) • (k : ZMod d) := by
          rw [← hdiv, add_sub_cancel_left]
        exact heq ▸ hsub
      have hr0 : r = 0 := by
        by_contra hr_ne
        have hr_pos : 0 < r := by omega
        exact Nat.find_min hex_k hr_lt ⟨hr_pos, hr_mem⟩
      exact Nat.dvd_of_mod_eq_zero hr0
    · rintro ⟨q, rfl⟩
      have hq : ((k * q : ℕ) : ZMod d) = q • (k : ZMod d) := by
        push_cast
        rw [nsmul_eq_mul, mul_comm]
      rw [hq]
      exact H.nsmul_mem hk_mem q
  have hk_dvd_d : k ∣ d := (hk_iff d).mp (by simp)
  have hH_val : ∀ x : ZMod d, x ∈ H ↔ k ∣ x.val := fun x ↦ by
    rw [← hk_iff x.val, ZMod.natCast_zmod_val]
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / k)
  have hζ : IsPrimitiveRoot ζ k := Complex.isPrimitiveRoot_exp k (by omega)
  have hζ_d : ζ ^ d = 1 := (hζ.pow_eq_one_iff_dvd d).mpr hk_dvd_d
  let χ : ZMod d → ℂ := fun x ↦ ζ ^ x.val
  have hχ_nat : ∀ m : ℕ, χ (m : ZMod d) = ζ ^ m := by
    intro m
    dsimp [χ]
    rw [ZMod.val_natCast]
    conv_rhs => rw [← Nat.div_add_mod m d, pow_add, pow_mul, hζ_d, one_pow, one_mul]
  have hχ_zero : χ 0 = 1 := by
    simpa using hχ_nat 0
  have hχ_add : ∀ x y : ZMod d, χ (x + y) = χ x * χ y := by
    intro x y
    have hxy : x + y = ((x.val + y.val : ℕ) : ZMod d) := by
      push_cast
      simp
    rw [hxy, hχ_nat, pow_add]
  have hχ_nsmul : ∀ (m : ℕ) (x : ZMod d), χ (m • x) = (χ x) ^ m := by
    intro m x
    induction m with
    | zero => simp [hχ_zero]
    | succ m ih => rw [succ_nsmul, hχ_add, ih, pow_succ]
  have hχ_sum : ∀ (s : Finset (Fin n)) (f : Fin n → ZMod d),
      χ (∑ a ∈ s, f a) = ∏ a ∈ s, χ (f a) := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simp [hχ_zero]
    | insert a s ha ih => rw [Finset.sum_insert ha, hχ_add, ih, Finset.prod_insert ha]
  have hχ_eq_one : ∀ x : ZMod d, χ x = 1 ↔ x ∈ H := fun x ↦ by
    dsimp [χ]
    rw [hζ.pow_eq_one_iff_dvd, hH_val]
  have hχ1_ne : χ 1 ≠ 1 := fun h1 ↦ h1_not_H ((hχ_eq_one 1).mp h1)
  have hsum_zero : (∑ x : ZMod d, χ x) = 0 := by
    have hshift : χ 1 * (∑ x : ZMod d, χ x) = ∑ x : ZMod d, χ x := calc
      χ 1 * (∑ x : ZMod d, χ x)
          = ∑ x : ZMod d, χ 1 * χ x := Finset.mul_sum _ _ _
      _ = ∑ x : ZMod d, χ (1 + x) := Finset.sum_congr rfl fun x _ ↦ (hχ_add 1 x).symm
      _ = ∑ x : ZMod d, χ x := Equiv.sum_comp (Equiv.addLeft (1 : ZMod d)) χ
    have hmul0 : (χ 1 - 1) * (∑ x : ZMod d, χ x) = 0 := by
      rw [sub_mul, one_mul, hshift, sub_self]
    exact (mul_eq_zero.mp hmul0).resolve_left (sub_ne_zero.mpr hχ1_ne)
  have hprod_zero : (∏ i : Fin n, ∑ r : Fin (β i), (χ (g i)) ^ (r : ℕ)) = 0 := by
    rw [Fintype.prod_sum]
    have h1 : (∑ c : (∀ i : Fin n, Fin (β i)), ∏ i : Fin n, (χ (g i)) ^ (c i : ℕ)) =
        ∑ c : (∀ i : Fin n, Fin (β i)), χ (φ c) := by
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      dsimp only [φ]
      rw [hχ_sum]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [hχ_nsmul]
    rw [h1]
    exact (Fintype.sum_bijective φ hφ_bij _ _ (fun _ ↦ rfl)).trans hsum_zero
  rcases Finset.prod_eq_zero_iff.mp hprod_zero with ⟨j, _, hj_zero⟩
  have hj_not_J : j ∉ J := by
    intro hjJ
    let ej : ∀ i : Fin n, Fin (β i) :=
      fun i ↦ if i = j then ⟨1, by have := hβ2 i; omega⟩ else ⟨0, hβ0 i⟩
    have hej_supp : ∀ i ∉ J, (ej i : ℕ) = 0 := by
      intro i hi
      have hij : i ≠ j := fun h ↦ hi (h ▸ hjJ)
      simp [ej, hij]
    have hej_sum : (∑ i : Fin n, (ej i : ℕ) • g i) = g j := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
      have hrest : ∑ i ∈ Finset.univ.erase j, (ej i : ℕ) • g i = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        simp [ej, Finset.ne_of_mem_erase hi]
      rw [hrest, add_zero]
      simp [ej]
    have hgj_H : g j ∈ H := (hHJ (g j)).mpr ⟨ej, hej_supp, hej_sum⟩
    have hχgj : χ (g j) = 1 := (hχ_eq_one (g j)).mpr hgj_H
    have hsum_β : (∑ r : Fin (β j), (χ (g j)) ^ (r : ℕ)) = (β j : ℂ) := by
      simp [hχgj]
    rw [hsum_β] at hj_zero
    exact Nat.cast_ne_zero.mpr (by have := hβ2 j; omega) hj_zero
  have hβjg_H : β j • g j ∈ H := by
    have hgeom : (χ (g j)) ^ (β j) - 1 = 0 := by
      rw [← geom_sum_mul (χ (g j)) (β j), ← Fin.sum_univ_eq_sum_range, hj_zero, zero_mul]
    have hpow1 : (χ (g j)) ^ (β j) = 1 := sub_eq_zero.mp hgeom
    exact (hχ_eq_one (β j • g j)).mp (by rw [hχ_nsmul, hpow1])
  let H' : AddSubgroup (ZMod d) :=
    { carrier := { x : ZMod d | ∃ h ∈ H, ∃ r : ℕ, x = h + r • g j }
      zero_mem' := ⟨0, H.zero_mem, 0, by simp⟩
      add_mem' := by
        rintro _ _ ⟨h₁, hh₁, r₁, rfl⟩ ⟨h₂, hh₂, r₂, rfl⟩
        refine ⟨h₁ + h₂, H.add_mem hh₁ hh₂, r₁ + r₂, ?_⟩
        rw [add_nsmul]
        abel
      neg_mem' := by
        rintro _ ⟨h, hh, r, rfl⟩
        let M : ℕ := d * (r + 1)
        have hr_le : r ≤ M := calc
          r ≤ r + 1 := by omega
          _ = 1 * (r + 1) := by ring
          _ ≤ d * (r + 1) := Nat.mul_le_mul_right (r + 1) hd_pos
        have hMg : M • g j = 0 := by
          have hd0 : d • g j = 0 := by simp [nsmul_eq_mul]
          change (d * (r + 1)) • g j = 0
          rw [mul_nsmul, hd0, smul_zero]
        refine ⟨-h, H.neg_mem hh, M - r, ?_⟩
        symm
        apply eq_neg_of_add_eq_zero_left
        have hMr : M - r + r = M := by omega
        calc
          ((-h + (M - r) • g j) + (h + r • g j))
              = (-h + h) + ((M - r) • g j + r • g j) := by abel
          _ = 0 + (M - r + r) • g j := by rw [neg_add_cancel, ← add_nsmul]
          _ = M • g j := by rw [zero_add, hMr]
          _ = 0 := hMg }
  refine ⟨j, H', hj_not_J, hβjg_H, ?_⟩
  intro x
  constructor
  · rintro ⟨h, hh, r, rfl⟩
    let q : ℕ := r / β j
    let rem : ℕ := r % β j
    have hrem_lt : rem < β j := Nat.mod_lt r (hβ0 j)
    have hr_split : r • g j = q • (β j • g j) + rem • g j := by
      conv_lhs => rw [← Nat.div_add_mod r (β j)]
      rw [add_nsmul, mul_nsmul]
    let h₁ : ZMod d := h + q • (β j • g j)
    have hh₁ : h₁ ∈ H := H.add_mem hh (H.nsmul_mem hβjg_H q)
    rcases (hHJ h₁).mp hh₁ with ⟨c₀, hc₀_supp, hc₀_sum⟩
    have hc₀_j : (c₀ j : ℕ) = 0 := hc₀_supp j hj_not_J
    let c : ∀ i : Fin n, Fin (β i) := Function.update c₀ j ⟨rem, hrem_lt⟩
    refine ⟨c, ?_, ?_⟩
    · intro i hi
      have hij : i ≠ j := fun heq ↦ hi (heq ▸ Finset.mem_insert_self j J)
      have hiJ : i ∉ J := fun hm ↦ hi (Finset.mem_insert_of_mem hm)
      simpa [c, hij] using hc₀_supp i hiJ
    · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
      have hrest : ∑ i ∈ Finset.univ.erase j, (c i : ℕ) • g i =
          ∑ i ∈ Finset.univ.erase j, (c₀ i : ℕ) • g i := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        simp [c, Finset.ne_of_mem_erase hi]
      have hc₀_erase : ∑ i ∈ Finset.univ.erase j, (c₀ i : ℕ) • g i = h₁ := by
        rw [← hc₀_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ j), hc₀_j, zero_nsmul, zero_add]
      rw [hrest, hc₀_erase]
      simp only [c, Function.update_self]
      rw [hr_split]
      dsimp [h₁, rem]
      abel
  · rintro ⟨c, hc_supp, rfl⟩
    let c₀ : ∀ i : Fin n, Fin (β i) := fun i ↦ if i = j then ⟨0, hβ0 i⟩ else c i
    have hc₀_supp : ∀ i ∉ J, (c₀ i : ℕ) = 0 := by
      intro i hiJ
      by_cases hij : i = j
      · simp [c₀, hij]
      · have hi_ins : i ∉ insert j J := by simp [hij, hiJ]
        simpa [c₀, hij] using hc_supp i hi_ins
    have hc₀_H : (∑ i : Fin n, (c₀ i : ℕ) • g i) ∈ H :=
      (hHJ _).mpr ⟨c₀, hc₀_supp, rfl⟩
    refine ⟨∑ i : Fin n, (c₀ i : ℕ) • g i, hc₀_H, (c j : ℕ), ?_⟩
    rw [← Finset.add_sum_erase _ (fun i ↦ (c i : ℕ) • g i) (Finset.mem_univ j)]
    rw [← Finset.add_sum_erase _ (fun i ↦ (c₀ i : ℕ) • g i) (Finset.mem_univ j)]
    have hrest : ∑ i ∈ Finset.univ.erase j, (c i : ℕ) • g i =
        ∑ i ∈ Finset.univ.erase j, (c₀ i : ℕ) • g i := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      simp [c₀, Finset.ne_of_mem_erase hi]
    simp only [c₀, ↓reduceIte, zero_nsmul, zero_add, hrest]
    abel

private lemma flatRectangleNonSingularNat_holds : FlatRectangleNonSingularNat := by
  classical
  intro S S' hS hS' hflat n s β hs hrect t B hfact
  rcases exists_gcd_diff hS' with ⟨d', hd'pos, hd'_dvd, ⟨a', ha'S', b', hb'S', hab'⟩⟩
  rcases hS with ⟨G, hGne, hGpos, hGcl⟩
  rcases hS' with ⟨G', hG'ne, hG'pos, hG'cl⟩
  let f : ℕ →+ ℕ :=
    { toFun := fun k ↦ d' * k
      map_zero' := mul_zero d'
      map_add' := mul_add d' }
  have hf : Function.Injective f := fun x y hxy ↦ Nat.eq_of_mul_eq_mul_left hd'pos hxy
  let divd : ℕ → ℕ := fun x ↦ x / d'
  have hdiv_S' : ∀ x ∈ S', f (divd x) = x := fun x hx ↦ Nat.mul_div_cancel' (hd'_dvd x hx)
  let G₁ : Finset ℕ := G.image divd
  let G'₁ : Finset ℕ := G'.image divd
  let S₁ : AddSubmonoid ℕ := AddSubmonoid.closure (G₁ : Set ℕ)
  let S'₁ : AddSubmonoid ℕ := AddSubmonoid.closure (G'₁ : Set ℕ)
  have hS₁_num : IsNumericalSemigroup S₁ := by
    refine ⟨G₁, hGne.image divd, ?_, rfl⟩
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨g, hg, rfl⟩
    have hgS' : g ∈ S' := hflat.1 (hGcl ▸ AddSubmonoid.subset_closure hg)
    have hmul : d' * divd g = g := hdiv_S' g hgS'
    have hg0 : 0 < g := hGpos g hg
    by_contra h0
    have h0' : divd g = 0 := by omega
    rw [h0', mul_zero] at hmul
    omega
  have hS₁_map : S₁.map f = S := by
    dsimp [S₁, G₁]
    rw [Finset.coe_image, map_closure_eq, ← Set.image_comp]
    have himg : (f ∘ divd) '' (G : Set ℕ) = (G : Set ℕ) := by
      ext x
      constructor
      · rintro ⟨g, hg, rfl⟩
        have hgS' : g ∈ S' := hflat.1 (hGcl ▸ AddSubmonoid.subset_closure hg)
        simpa [Function.comp] using (hdiv_S' g hgS').symm ▸ hg
      · intro hx
        have hxS' : x ∈ S' := hflat.1 (hGcl ▸ AddSubmonoid.subset_closure hx)
        exact ⟨x, hx, hdiv_S' x hxS'⟩
    rw [himg, hGcl]
  have hS'₁_map : S'₁.map f = S' := by
    dsimp [S'₁, G'₁]
    rw [Finset.coe_image, map_closure_eq, ← Set.image_comp]
    have himg : (f ∘ divd) '' (G' : Set ℕ) = (G' : Set ℕ) := by
      ext x
      constructor
      · rintro ⟨g, hg, rfl⟩
        have hgS' : g ∈ S' := hG'cl ▸ AddSubmonoid.subset_closure hg
        simpa [Function.comp] using (hdiv_S' g hgS').symm ▸ hg
      · intro hx
        have hxS' : x ∈ S' := hG'cl ▸ AddSubmonoid.subset_closure hx
        exact ⟨x, hx, hdiv_S' x hxS'⟩
    rw [himg, hG'cl]
  subst hS₁_map hS'₁_map
  rcases ha'S' with ⟨u, hu, rfl⟩
  rcases hb'S' with ⟨v, hv, rfl⟩
  have h1_diff : InDiff S'₁ 1 := by
    refine ⟨u, hu, v, hv, ?_⟩
    have h1 : (d' : ℤ) * ((u : ℤ) - (v : ℤ)) = (d' : ℤ) * 1 := by
      have hab'2 : ((d' * u : ℕ) : ℤ) - ((d' * v : ℕ) : ℤ) = (d' : ℤ) := hab'
      push_cast at hab'2
      linarith
    exact mul_left_cancel₀ (by omega : (d' : ℤ) ≠ 0) h1
  have hs_mem : ∀ i : Fin n, ∃ k ∈ S'₁, f k = s i := fun i ↦ by
    have hi : IsMinimalApery (S₁.map f) (S'₁.map f) (s i) := by
      change s i ∈ minimalAperySet (S₁.map f) (S'₁.map f)
      rw [← hs.2]
      exact ⟨i, rfl⟩
    exact hi.1.1
  have ht_mem : ∀ i : Fin n, ∃ k ∈ S₁, f k = t i := fun i ↦ (hfact i).1
  let s₁ : Fin n → ℕ := fun i ↦ Classical.choose (hs_mem i)
  let t₁ : Fin n → ℕ := fun i ↦ Classical.choose (ht_mem i)
  have hs₁_eq : f ∘ s₁ = s := funext fun i ↦ (Classical.choose_spec (hs_mem i)).2
  have ht₁_eq : f ∘ t₁ = t := funext fun i ↦ (Classical.choose_spec (ht_mem i)).2
  rw [← hs₁_eq] at hs hrect hfact
  rw [← ht₁_eq] at hfact
  have hflat₁ : IsFlatAlg S₁ S'₁ := (isFlatAlg_map_iff hf S₁ S'₁).mp hflat
  have hs₁ : IsMinimalEnumeration S₁ S'₁ s₁ := (isMinimalEnumeration_map_iff hf S₁ S'₁ s₁).mp hs
  have hrect₁ : IsRectangle S₁ S'₁ s₁ β := (isRectangle_map_iff hf S₁ S'₁ s₁ β).mp hrect
  have hfact₁ : IsRectangleFactorization S₁ s₁ β t₁ B :=
    (isRectangleFactorization_map_iff hf S₁ s₁ β t₁ B).mp hfact
  have hβ2 : ∀ i : Fin n, 2 ≤ β i := two_le_beta_of_isRectangle hs₁ hrect₁
  have hβ0 : ∀ i : Fin n, 0 < β i := fun i ↦ by have := hβ2 i; omega
  rcases exists_gcd_diff hS₁_num with ⟨d, hd_pos, hd_dvd, hd_diff⟩
  have : NeZero d := ⟨Nat.ne_of_gt hd_pos⟩
  let g : Fin n → ZMod d := fun i ↦ (s₁ i : ZMod d)
  let φ : (∀ i : Fin n, Fin (β i)) → ZMod d := fun c ↦ ∑ i : Fin n, (c i : ℕ) • g i
  have hφ_bij : Function.Bijective φ :=
    box_mod_bijective hd_pos hd_dvd hd_diff h1_diff hflat₁ hrect₁
  intro hdet0
  rcases Matrix.exists_mulVec_eq_zero_iff.mpr hdet0 with ⟨v, hv_ne, hMv⟩
  have hchain : ∀ m : ℕ, m ≤ n →
      ∃ (J : Finset (Fin n)) (H : AddSubgroup (ZMod d)),
        J.card = m ∧
        (∀ x : ZMod d, x ∈ H ↔
          ∃ c : (∀ i : Fin n, Fin (β i)), (∀ i ∉ J, (c i : ℕ) = 0) ∧ φ c = x) ∧
        (∀ i ∈ J, v i = 0) := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨∅, ⊥, rfl, ?_, by simp⟩
      intro x
      rw [AddSubgroup.mem_bot]
      constructor
      · rintro rfl
        refine ⟨fun i ↦ ⟨0, hβ0 i⟩, by simp, ?_⟩
        simp [φ]
      · rintro ⟨c, hc0, rfl⟩
        have hall0 : ∀ i : Fin n, (c i : ℕ) = 0 := fun i ↦ hc0 i (by simp)
        simp [φ, hall0]
    | succ m ih =>
      intro hm1
      rcases ih (by omega) with ⟨J, H, hJ_card, hHJ, hvJ⟩
      have hJ_lt : J.card < n := by omega
      rcases cyclic_hajos_step hd_pos hβ2 hφ_bij J hJ_lt H hHJ with
        ⟨j, H', hj_not_J, hβjg_H, hH'J⟩
      have hBj_out : ∀ m' : Fin n, m' ∉ J → B j m' = 0 := by
        intro m' hm'
        let bj : ∀ i : Fin n, Fin (β i) := fun i ↦ ⟨B j i, (hfact₁ j).2.1 i⟩
        have htj_zero : (t₁ j : ZMod d) = 0 :=
          (ZMod.natCast_eq_zero_iff (t₁ j) d).mpr (hd_dvd (t₁ j) (hfact₁ j).1)
        have hφ_bj : φ bj = β j • g j := by
          have hrel := congrArg (fun k : ℕ ↦ (k : ZMod d)) (hfact₁ j).2.2.2
          push_cast at hrel
          simp only [nsmul_eq_mul, htj_zero, zero_add] at hrel
          dsimp [φ, bj, g]
          simpa [nsmul_eq_mul] using hrel.symm
        rcases (hHJ (β j • g j)).mp hβjg_H with ⟨c, hc_supp, hc_eq⟩
        have hbj_eq : bj = c := hφ_bij.1 (hφ_bj.trans hc_eq.symm)
        have h1 := congrArg (fun w : (∀ i : Fin n, Fin (β i)) ↦ (w m' : ℕ)) hbj_eq
        exact h1.trans (hc_supp m' hm')
      have hvj : v j = 0 := by
        have hrow : ∑ m' : Fin n, logYZMatrix β B j m' * v m' = 0 := congr_fun hMv j
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at hrow
        have hoff : ∑ m' ∈ Finset.univ.erase j, logYZMatrix β B j m' * v m' = 0 := by
          refine Finset.sum_eq_zero fun m' hm' ↦ ?_
          have hm'_ne : m' ≠ j := Finset.ne_of_mem_erase hm'
          by_cases hm'J : m' ∈ J
          · simp [hvJ m' hm'J]
          · have hB0 : B j m' = 0 := hBj_out m' hm'J
            have hj_ne : j ≠ m' := hm'_ne.symm
            simp [logYZMatrix, hj_ne, hB0]
        rw [hoff, add_zero] at hrow
        have hdiag : logYZMatrix β B j j = (β j : ℤ) := by simp [logYZMatrix]
        rw [hdiag] at hrow
        have hβ_ne : (β j : ℤ) ≠ 0 := by have := hβ2 j; omega
        exact (mul_eq_zero.mp hrow).resolve_left hβ_ne
      refine ⟨insert j J, H', ?_, hH'J, ?_⟩
      · simp [hj_not_J, hJ_card]
      · intro i hi
        rcases Finset.mem_insert.mp hi with rfl | hiJ
        · exact hvj
        · exact hvJ i hiJ
  rcases hchain n (le_refl n) with ⟨J, _, hJ_card, _, hvJ⟩
  have hJ_univ : J = Finset.univ :=
    Finset.eq_univ_of_card J (by simpa using hJ_card)
  apply hv_ne
  funext i
  exact hvJ i (hJ_univ ▸ Finset.mem_univ i)

end ProofOfQuestion2

/-- Positive resolution of Huang–Jafari (2019), Section 4, Questions 4.13 (Question 2):
Every rectangle of Apéry monomials of a flat numerical semigroup algebra is non-singular. -/
theorem huang_jafari_flat_rectangle_nonsingular : FlatRectangleNonSingular :=
  flatRectangleNonSingular_iff_nat.mpr flatRectangleNonSingularNat_holds

end HuangJafari
