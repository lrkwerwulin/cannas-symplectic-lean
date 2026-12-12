import CannasHarness.Chapter28ActualNativeComparisonPencilCoefficients

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section
open Set Filter Function
open scoped Manifold ContDiff Topology
namespace CannasHarness.Chapter28ActualNativeComparisonPencilWindow
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch07TwoFormNondegenerateOpen
open CannasHarness.Chapter28ActualLocalNativeComparisonSmooth
open CannasHarness.Chapter28ActualNativeComparisonPencilCoefficients

variable {E F M N : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]
local notation "I₀" => 𝓘(ℝ,E)
local notation "I₁" => 𝓘(ℝ,F)
local notation "unitTime" => (Icc (0:ℝ) 1)

/-- Left radical zero on the full original native tangent fiber. -/
def actualNativeComparisonPointRadicalZero (A:Form E M 2) (p:M) : Prop :=
  radicalZero (show E [⋀^Fin 2]→L[ℝ]ℝ from A p)

section Change
variable {V:Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem actualNativeRadicalZero_comp (A:V [⋀^Fin 2]→L[ℝ]ℝ) (D:V≃L[ℝ]V) :
    radicalZero (A.compContinuousLinearMap D.toContinuousLinearMap) ↔ radicalZero A := by
  have he (u v:V) : (A.compContinuousLinearMap D.toContinuousLinearMap) ![u,v]=A ![D u,D v] := by
    change A (D ∘ ![u,v])=_
    apply congrArg A
    funext i
    fin_cases i <;> rfl
  constructor
  · intro h u hu
    have hx : D.symm u=0 := h (D.symm u) (fun v↦
      (he (D.symm u) v).trans (by rw [D.apply_symm_apply]; exact hu (D v)))
    exact (D.apply_symm_apply u).symm.trans ((congrArg D hx).trans (map_zero D))
  · intro h u hu
    apply D.injective
    rw [map_zero]
    apply h (D u)
    intro v
    have hz := (he u (D.symm v)).symm.trans (hu (D.symm v))
    rwa [D.apply_symm_apply] at hz
end Change

theorem actualNativeRadicalZero_inChart (A:Form E M 2) (p:M) (y:E)
    (hy:y∈(chartAt E p).target) :
    radicalZero (Form.inChart A p y) ↔ actualNativeComparisonPointRadicalZero A ((chartAt E p).symm y) := by
  let c := chartAt E p
  let d : E≃L[ℝ]E := (mdifferentiable_chart (I:=I₀) p).symm.mfderiv hy
  change radicalZero ((show E [⋀^Fin 2]→L[ℝ]ℝ from A (c.symm y)).compContinuousLinearMap d.toContinuousLinearMap)↔_
  exact actualNativeRadicalZero_comp _ d

/-- True open spacetime locus for the actual affine pencil on
the genuine partial-comparison domain. -/
def actualNativeComparisonPencilOpenLocus
    (C:PartialDiffeomorph I₀ I₁ M N ∞) (A:Form E M 2) (B:Form F N 2) : Set (ℝ×M) :=
  {z|z.2∈C.source ∧ actualNativeComparisonPointRadicalZero (actualNativeComparisonAffinePencil C A B z.1) z.2}

variable [FiniteDimensional ℝ E]

theorem actualNativeComparisonPencilOpenLocus_open
    (C:PartialDiffeomorph I₀ I₁ M N ∞) (A:Form E M 2) (B:Form F N 2)
    (hA:A.IsSmooth) (hB:B.IsSmooth) :
    IsOpen (actualNativeComparisonPencilOpenLocus C A B) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro ⟨t,x⟩ ⟨hx,hND⟩
  let c := chartAt E x
  let y := c x
  let W := actualNativeCoefficientDomain (E:=E) C.source x
  let P : ℝ×E→E [⋀^Fin 2]→L[ℝ]ℝ := fun z↦Form.inChart (actualNativeComparisonAffinePencil C A B z.1) x z.2
  have hc : x∈c.source := mem_chart_source E x
  have hy : y∈c.target := c.map_source hc
  have hInv : c.symm y=x := c.left_inv hc
  have hyU : c.symm y∈C.source := hInv.symm ▸ hx
  have hyW : y∈W := ⟨hy,hyU⟩
  have hW : IsOpen W := actualNativeCoefficientDomain_open C.source C.open_source x
  have hh : ContDiffAt ℝ ∞ P (t,y) :=
    (actualNativeComparisonAffinePencil_jointSmooth C A B hA hB x (t,y) ⟨mem_univ _,hyW⟩).contDiffAt
      ((isOpen_univ.prod hW).mem_nhds ⟨mem_univ _,hyW⟩)
  have hJ : ContinuousAt (fun z:ℝ×M↦(z.1,c z.2)) (t,x) :=
    continuous_fst.continuousAt.prodMk ((c.continuousAt hc).comp continuous_snd.continuousAt)
  have hCont : ContinuousAt (fun z:ℝ×M↦P (z.1,c z.2)) (t,x) :=
    ContinuousAt.comp (f:=fun z : ℝ×M↦(z.1,c z.2)) (g:=P) hh.continuousAt hJ
  have hrad : radicalZero (P (t,y)) :=
    (actualNativeRadicalZero_inChart (actualNativeComparisonAffinePencil C A B t) x y hy).2 (hInv.symm ▸ hND)
  have hNear : ∀ᶠ z:ℝ×M in 𝓝 (t,x),radicalZero (P (z.1,c z.2)) :=
    hCont (actualNativeCoefficientRadicalZero_isOpen.mem_nhds hrad)
  have hSrc : ∀ᶠ z:ℝ×M in 𝓝 (t,x),z.2∈C.source :=
    continuous_snd.continuousAt (C.open_source.mem_nhds hx)
  have hChart : ∀ᶠ z:ℝ×M in 𝓝 (t,x),z.2∈c.source :=
    continuous_snd.continuousAt (c.open_source.mem_nhds hc)
  filter_upwards [hNear,hSrc,hChart] with z hz hzs hzc
  have h := (actualNativeRadicalZero_inChart (actualNativeComparisonAffinePencil C A B z.1) x
    (c z.2) (c.map_source hzc)).1 hz
  exact ⟨hzs,(c.left_inv hzc) ▸ h⟩

/-- Spatial open window on which every actual closed-unit-time
pencil tensor is nondegenerate. -/
def actualNativeComparisonPencilWindow
    (C:PartialDiffeomorph I₀ I₁ M N ∞) (A:Form E M 2) (B:Form F N 2) : Set M :=
  {x|x∈C.source ∧ ∀t∈unitTime,actualNativeComparisonPointRadicalZero
    (actualNativeComparisonAffinePencil C A B t) x}

theorem actualNativeComparisonPencilWindow_open
    (C:PartialDiffeomorph I₀ I₁ M N ∞) (A:Form E M 2) (B:Form F N 2)
    (hA:A.IsSmooth) (hB:B.IsSmooth) :
    IsOpen (actualNativeComparisonPencilWindow C A B) := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  let S := actualNativeComparisonPencilOpenLocus C A B
  have hS : IsOpen S := actualNativeComparisonPencilOpenLocus_open C A B hA hB
  have hprod : unitTime×ˢ({x}:Set M)⊆S := by
    rintro ⟨t,p⟩ ⟨ht,hp⟩
    have hp' : p=x := mem_singleton_iff.mp hp
    subst p
    exact ⟨hx.1,hx.2 t ht⟩
  obtain ⟨T,U,_,hU,hT,hxU,hTU⟩ := generalized_tube_lemma isCompact_Icc isCompact_singleton hS hprod
  apply Filter.mem_of_superset (hU.mem_nhds (hxU (mem_singleton x)))
  intro p hp
  have ha (t:ℝ) (ht:t∈unitTime) : (t,p)∈S := hTU ⟨hT ht,hp⟩
  exact ⟨(ha 0 (by simp)).1,fun t ht↦(ha t ht).2⟩

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,F) ∞ N] in
/-- Every literal nondegenerate center where the compared forms
agree is actually inside the same uniform open domain. -/
theorem actualNativeComparisonPencilWindow_mem_of_center
    (C:PartialDiffeomorph I₀ I₁ M N ∞) (A:Form E M 2) (B:Form F N 2)
    (x:M) (hx:x∈C.source) (hA:actualNativeComparisonPointRadicalZero A x)
    (hC:Form.pullback (C:M→N) B x=A x) :
    x∈actualNativeComparisonPencilWindow C A B := by
  refine ⟨hx,?_⟩
  intro t _
  have he : actualNativeComparisonAffinePencil C A B t x=A x := by
    change A x+t•(Form.pullback (C:M→N) B x-A x)=A x
    rw [hC,sub_self,smul_zero,add_zero]
  change radicalZero (show E [⋀^Fin 2]→L[ℝ]ℝ from actualNativeComparisonAffinePencil C A B t x)
  exact he.symm ▸ hA

end CannasHarness.Chapter28ActualNativeComparisonPencilWindow
