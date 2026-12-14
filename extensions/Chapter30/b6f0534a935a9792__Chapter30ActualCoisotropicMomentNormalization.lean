import CannasHarness.Chapter30ActualOriginalMomentEqualLocus

/-! The moment-map clause of the equivariant coisotropic footnote:
if the actual equivariant symplectic comparison fixing the embedded
locus is available, its largest agreement restriction is an actual
invariant smooth symplectic comparison and matches the full moments.
This result does not produce the initial equivariant comparison. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

noncomputable section
open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30OriginalMomentComparison
open CannasHarness.Chapter28ActualMomentMatchingOnInvariantOpen
open CannasHarness.Chapter28ActualNativeLocalFormTransport

variable {D G E F M N : Type} {Z : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]

local notation "IM" => 𝓘(ℝ,E)
local notation "IN" => 𝓘(ℝ,F)

/-- Two actual ambient open neighborhoods with the original restricted
comparison. The exact source and target characterizations give
maximality among restrictions of this same comparison. -/
structure ActualOriginalMomentMatchedComparison
    (a : SmoothAction D G E M) (b : SmoothAction D G F N)
  (U : Opens M) (V : Opens N) (e : Diffeomorph IM IN U V ∞)
  (Ω : SymplecticForm E M) (Ψ : SymplecticForm F N)
  (μ : M→D→L[ℝ]ℝ) (ν : N→D→L[ℝ]ℝ) (i₀ : Z→M) (i₁ : Z→N) where
  source : Opens M
  target : Opens N
  source_sub : (source : Set M) ⊆ U
  target_sub : (target : Set N) ⊆ V
  source_eq : ∀ x : U, x.val ∈ source ↔ ν (e x).val = μ x.val
  target_eq : ∀ y : V, y.val ∈ target ↔ ν y.val = μ (e.symm y).val
  source_invariant : ∀ (g : G) (x : M), x ∈ source → a.action g x ∈ source
  target_invariant : ∀ (g : G) (y : N), y ∈ target → b.action g y ∈ target
  d : Diffeomorph IM IN source target ∞
  d_val : ∀ x : source, (d x).val = (e ⟨x.val,source_sub x.property⟩).val
  d_symm_val : ∀ y : target, (d.symm y).val = (e.symm ⟨y.val,target_sub y.property⟩).val
  equivariant : ∀ (g : G) (x : source),
    (d ⟨a.action g x.val,source_invariant g x.val x.property⟩).val = b.action g (d x).val
  form : Form.pullback (E:=E) (F:=F) (d : source→target)
      (Form.pullback (E:=F) (F:=F) (Subtype.val : target→N) Ψ.form) =
    Form.pullback (E:=E) (F:=E) (Subtype.val : source→M) Ω.form
  moment : ∀ x : source, ν (d x).val = μ x.val
  anchor_source : ∀ z : Z, i₀ z ∈ source
  anchor_target : ∀ z : Z, i₁ z ∈ target
  anchor_eq : ∀ z : Z, (d ⟨i₀ z,anchor_source z⟩).val = i₁ z

/-- Recover the exact original moment-map part on genuine ambient
neighborhoods, retaining the whole marked locus. No ambient or
neighborhood connectedness, and no freeness, is necessary. -/
theorem exists_actual_original_coisotropic_moment_normalization
    (a : SmoothAction D G E M) (b : SmoothAction D G F N)
  (U : Opens M) (V : Opens N) (e : Diffeomorph IM IN U V ∞)
  (Ω : SymplecticForm E M) (Ψ : SymplecticForm F N)
  (μ : M→D→L[ℝ]ℝ) (ν : N→D→L[ℝ]ℝ) (i₀ : Z→M) (i₁ : Z→N)
    (hU : ∀ (g : G) (x : U), a.action g x.val ∈ U)
    (he : ∀ (g : G) (x : U),
      (e (actualInvariantOpenOrbit a U hU x g)).val = b.action g (e x).val)
    (hμ : IsMomentMap a Ω μ) (hν : IsMomentMap b Ψ ν)
    (hForm : Form.pullback (E:=E) (F:=F) (fun x : U ↦ (e x).val) Ψ.form =
      Form.pullback (E:=E) (F:=E) (Subtype.val : U→M) Ω.form)
    (hi₀ : ∀ z : Z, i₀ z ∈ U)
    (hi : ∀ z : Z, (e ⟨i₀ z,hi₀ z⟩).val = i₁ z)
    (hAnchor : ∀ z : Z, μ (i₀ z) = ν (i₁ z)) :
    Nonempty (ActualOriginalMomentMatchedComparison a b U V e Ω Ψ μ ν i₀ i₁) := by
  let f : U→N := fun x ↦ (e x).val
  have jV : ContMDiff IN IN ∞ (Subtype.val : V→N) := contMDiff_subtype_val
  have hf : ContMDiff IM IN ∞ f := jV.comp e.contMDiff
  let C := actualNativeMomentEqualLocus U f μ ν
  have hC : IsOpen C :=
    (actual_original_momentEqualLocus_isClopen a b U hU f hf he Ω Ψ μ ν hμ hν hForm).isOpen
  let W₀ := actualAmbientOpenImage U C hC
  let W₁ := actualAmbientComparisonTarget (E:=E) (F:=F) U V e C hC
  let d := actualAmbientRestrictedComparison (E:=E) (F:=F) U V e C hC
  let p₀ := actualAmbientOpenLift U C hC
  let p₁ := actualAmbientOpenLift V (e '' C) (e.toHomeomorph.isOpenMap _ hC)
  have hW₀ : (W₀ : Set M) ⊆ U := fun x hx ↦ (p₀ ⟨x,hx⟩).property
  have hW₁ : (W₁ : Set N) ⊆ V := fun y hy ↦ (p₁ ⟨y,hy⟩).property
  have s_eq (x : U) : x.val ∈ W₀ ↔ ν (e x).val = μ x.val :=
    actual_ambientOpenImage_mem_iff U C hC x
  have t_eq (y : V) : y.val ∈ W₁ ↔ ν y.val = μ (e.symm y).val := by
    change y.val ∈ actualAmbientOpenImage V ((e : U→V) '' C)
      (e.toHomeomorph.isOpenMap C hC) ↔ _
    rw [actual_ambientOpenImage_mem_iff V (e '' C) (e.toHomeomorph.isOpenMap _ hC) y]
    constructor
    · rintro ⟨x,hx,rfl⟩
      rw [e.symm_apply_apply]
      exact hx
    · intro hy
      refine ⟨e.symm y,?_,e.apply_symm_apply y⟩
      change ν (e (e.symm y)).val = μ (e.symm y).val
      rw [e.apply_symm_apply]
      exact hy
  have hCInv (g : G) (x : U) (hx : x ∈ C) :
      actualInvariantOpenOrbit a U hU x g ∈ C :=
    (actual_original_momentEqualLocus_invariant a b U hU f he Ω Ψ μ ν hμ hν g x).mpr hx
  have s_inv (g : G) (x : M) (hx : x ∈ W₀) : a.action g x ∈ W₀ := by
    let q := p₀ ⟨x,hx⟩
    exact (s_eq (actualInvariantOpenOrbit a U hU q g)).mpr
      (hCInv g q (actual_ambientOpenLift_mem U C hC ⟨x,hx⟩))
  have t_inv (g : G) (y : N) (hy : y ∈ W₁) : b.action g y ∈ W₁ := by
    change y ∈ (Subtype.val : V→N) '' ((e : U→V) '' C) at hy
    obtain ⟨_,⟨x,hx,rfl⟩,rfl⟩ := hy
    let q := actualInvariantOpenOrbit a U hU x g
    exact ⟨e q,⟨q,hCInv g x hx,rfl⟩,he g x⟩
  have d_eq (x : W₀) : (d x).val = (e ⟨x.val,hW₀ x.property⟩).val := rfl
  have d_inv_eq (y : W₁) : (d.symm y).val = (e.symm ⟨y.val,hW₁ y.property⟩).val := rfl
  have hd_eq (g : G) (x : W₀) :
      (d ⟨a.action g x.val,s_inv g x.val x.property⟩).val = b.action g (d x).val :=
    he g (p₀ x)
  have hd_mom (x : W₀) : ν (d x).val = μ x.val :=
    actual_ambientOpenLift_mem U C hC x
  have hzero (z : Z) : (⟨i₀ z,hi₀ z⟩ : U) ∈ C := by
    change ν (e ⟨i₀ z,hi₀ z⟩).val = μ (i₀ z)
    rw [hi z,hAnchor z]
  have hz₀ (z : Z) : i₀ z ∈ W₀ := ⟨⟨i₀ z,hi₀ z⟩,hzero z,rfl⟩
  have hz₁ (z : Z) : i₁ z ∈ W₁ :=
    ⟨e ⟨i₀ z,hi₀ z⟩,⟨⟨i₀ z,hi₀ z⟩,hzero z,rfl⟩,hi z⟩
  have hDform : Form.pullback (E:=E) (F:=F) (d : W₀→W₁)
        (Form.pullback (E:=F) (F:=F) (Subtype.val : W₁→N) Ψ.form) =
      Form.pullback (E:=E) (F:=E) (Subtype.val : W₀→M) Ω.form := by
    let j₀ : U→M := Subtype.val
    let k₀ : W₀→M := Subtype.val
    let k₁ : W₁→N := Subtype.val
    have hEq : k₁ ∘ (d : W₀→W₁) = f ∘ p₀ := rfl
    have hEq₀ : j₀ ∘ p₀ = k₀ := rfl
    have hp₀ := actual_ambientOpenLift_smooth (E:=E) U C hC
    have hk₁ : ContMDiff IN IN ∞ k₁ := contMDiff_subtype_val
    have hj₀ : ContMDiff IM IM ∞ j₀ := contMDiff_subtype_val
    funext x
    calc
      Form.pullback (E:=E) (d : W₀→W₁) (Form.pullback (E:=F) k₁ Ψ.form) x =
          Form.pullback (E:=E) (k₁ ∘ (d : W₀→W₁)) Ψ.form x :=
        (actualNativeForm_pullback_comp_at d k₁ Ψ.form x
          (d.contMDiff.mdifferentiableAt (by simp)) (hk₁.mdifferentiableAt (by simp))).symm
      _ = Form.pullback (E:=E) (f ∘ p₀) Ψ.form x := by rw [hEq]
      _ = Form.pullback (E:=E) p₀ (Form.pullback (E:=E) f Ψ.form) x :=
        actualNativeForm_pullback_comp_at p₀ f Ψ.form x
          (hp₀.mdifferentiableAt (by simp)) (hf.mdifferentiableAt (by simp))
      _ = Form.pullback (E:=E) p₀ (Form.pullback (E:=E) j₀ Ω.form) x := by rw [hForm]
      _ = Form.pullback (E:=E) (j₀ ∘ p₀) Ω.form x :=
        (actualNativeForm_pullback_comp_at p₀ j₀ Ω.form x
          (hp₀.mdifferentiableAt (by simp)) (hj₀.mdifferentiableAt (by simp))).symm
      _ = Form.pullback (E:=E) k₀ Ω.form x := by rw [hEq₀]
  exact ⟨⟨W₀,W₁,hW₀,hW₁,s_eq,t_eq,s_inv,t_inv,d,d_eq,d_inv_eq,hd_eq,
    hDform,hd_mom,hz₀,hz₁,fun z ↦ hi z⟩⟩

/-- The constructed agreement source contains every exact refinement
of the SAME comparison with the moment equality. -/
theorem ActualOriginalMomentMatchedComparison.source_maximal
    (a : SmoothAction D G E M) (b : SmoothAction D G F N)
  (U : Opens M) (V : Opens N) (e : Diffeomorph IM IN U V ∞)
  (Ω : SymplecticForm E M) (Ψ : SymplecticForm F N)
  (μ : M→D→L[ℝ]ℝ) (ν : N→D→L[ℝ]ℝ) (i₀ : Z→M) (i₁ : Z→N)
    (A : ActualOriginalMomentMatchedComparison a b U V e Ω Ψ μ ν i₀ i₁)
    (s : Set U) (hs : ∀ x ∈ s, ν (e x).val = μ x.val) :
    (Subtype.val : U→M) '' s ⊆ A.source := by
  rintro _ ⟨x,hx,rfl⟩
  exact (A.source_eq x).mpr (hs x hx)

#print axioms exists_actual_original_coisotropic_moment_normalization
#print axioms ActualOriginalMomentMatchedComparison.source_maximal
end CannasHarness.Smooth.Ch30OriginalMomentComparison
