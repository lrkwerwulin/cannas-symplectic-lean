import CannasHarness.Chapter28ActualStockFreeAngleShearDiffeomorph
import CannasHarness.Chapter28ActualNativeFreeCovectorTransition
import CannasHarness.Chapter28ActualSignedChartAffineEntry

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 18000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualStockAffineRemarking
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Smooth.Ch27IntegerSubtorus
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualBookMarkedMomentCoframe
open CannasHarness.Chapter28ActualStockPeriodExponentialJet
open CannasHarness.Chapter28ActualSignedChartAffineEntry
open CannasHarness.Chapter28ActualBookComparisonFromOriginalAffineCharts
open CannasHarness.Chapter28ActualNativeOriginalAffineSignedChart
open CannasHarness.Chapter28ActualStockFreeComplementTransition
open CannasHarness.Chapter28ActualStockFreeAngleShearDiffeomorph
open CannasHarness.Chapter28ActualNativeFreeCovectorTransition

variable {N I J I' J' Y E M:Type} [Fintype N] [Fintype I] [Fintype J] [Fintype I'] [Fintype J']
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "G" => (N→Circle)
local notation "Dɢ" => CircleProductModel N
local notation "L" => (J→Circle)
local notation "L'" => (J'→Circle)
local notation "A" => (I→Circle)
local notation "A'" => (I'→Circle)
local notation "D" => CircleProductModel J
local notation "D'" => CircleProductModel J'
local notation "W" => (I→ℂ)
local notation "W'" => (I'→ℂ)
local notation "X" => (L×(Y×W))
local notation "X'" => (L'×(Y×W'))
local instance ambientAtlas : ChartedSpace Dɢ G := standardCircleProductChartedSpace N
local instance newFreeAtlas : ChartedSpace D L := standardCircleProductChartedSpace J
local instance oldFreeAtlas : ChartedSpace D' L' := standardCircleProductChartedSpace J'
local instance oldActiveAtlas : ChartedSpace (CircleProductModel I') A' := standardCircleProductChartedSpace I'
local instance newMixedAtlas : ChartedSpace (D×(Y×W)) X := prodChartedSpace D L (Y×W) (Y×W)
local instance oldMixedAtlas : ChartedSpace (D'×(Y×W')) X' := prodChartedSpace D' L' (Y×W') (Y×W')

variable (p : I'≃I)

/-- Reindex genuine complex slice coordinates linearly. -/
def actualStockActiveSliceReindex : W→L[ℝ]W' where
  toFun w i' := w (p i')
  map_add' := fun _ _↦rfl
  map_smul' := fun _ _↦rfl
  cont := continuous_pi (fun i'↦continuous_apply (p i'))

/-- Re-mark an existing actual native affine Hamiltonian chart with
an entirely different free integral complement, holding fixed the
same literal primitive active columns up to permutation. A genuine
smooth angle/phase coordinate shear is constructed. The original
moment invariance removes the angle-dependent phase from the affine
tail; the original coframe is transported on the exact same native
covectors. The original center and open target are unchanged. -/
theorem exists_actualStockAffineChart_change_mark
    (ψ:SmoothAction Dɢ G E M) (η:SymplecticForm E M) (μ:M→Dɢ→L[ℝ]ℝ)
    (hμ:IsMomentMap ψ η μ)
    (B:Basis (I⊕J) ℤ (N→ℤ)) (B':Basis (I'⊕J') ℤ (N→ℤ))
    (R:Basis (I⊕J) ℝ (N→ℝ)) (R':Basis (I'⊕J') ℝ (N→ℝ))
    (hR:∀i:I⊕J,realIntegerLatticePoint (B i)=R i)
    (hR':∀i:I'⊕J',realIntegerLatticePoint (B' i)=R' i)
    (he:∀i':I',B' (Sum.inl i')=B (Sum.inl (p i')))
    (H H':Subgroup G) (χ:H≃*A) (χ':H'≃*A')
    (hMark:∀t:A,(χ.symm t).val=integerTorusHom (fun n i↦B (Sum.inl i) n) t)
    (hMark':∀t:A',(χ'.symm t).val=integerTorusHom (fun n i↦B' (Sum.inl i) n) t)
    (γ:ℝ)
    (C:ActualStockMixedAffineChart Y B' R' H' (actualFullStockCharacterRepresentation I' H' χ'.toMonoidHom)
      (ContinuousLinearEquiv.refl ℝ W') (Equiv.refl I') γ ψ μ) :
    ∃ C₀:ActualStockMixedAffineChart Y B R H (actualFullStockCharacterRepresentation I H χ.toMonoidHom)
      (ContinuousLinearEquiv.refl ℝ W) (Equiv.refl I) γ ψ μ,
      C₀.nativeChart.target=C.nativeChart.target ∧
      ∀l:L,C₀.nativeChart (l,0,0)=C.nativeChart (actualStockFreeTransitionIso B B' p he l,0,0) := by
  let f := actualStockFreeTransitionIso B B' p he
  let g := actualStockActiveCorrection B B'
  let F := actualStockFreeAngleShearDiffeomorph (Y:=Y) f g p
    (actualStockFreeTransition_contMDiff B B') (actualStockFreeTransition_contMDiff B' B)
    (actualStockActiveCorrection_contMDiff B B')
  let Q := F.toPartialDiffeomorph.trans C.nativeChart
  let r := actualStockActiveSliceReindex p
  let ρ := actualFullStockCharacterRepresentation I H χ.toMonoidHom
  let ρ' := actualFullStockCharacterRepresentation I' H' χ'.toMonoidHom
  have hRₐ (i':I') : R' (Sum.inl i')=R (Sum.inl (p i')) :=
    (hR' _).symm.trans ((congrArg realIntegerLatticePoint (he i')).trans (hR _))
  have hSrc (x:X) : x∈Q.source ↔ F x∈C.nativeChart.source := by
    change x∈(univ:Set X) ∧ F x∈C.nativeChart.source ↔_
    simp only [mem_univ,true_and]
  have haxis (l:L) : F (l,0,0)=(f l,0,0) := actualStockFreeAngleShear_axis f g p l
  have hcenter : F (1,0,0)=(1,0,0) := by rw [haxis,map_one f]
  let oldH (l:L) (h:H) : H' := χ'.symm (g l*(fun i'↦χ h (p i')))
  have hPhase (l:L) (h:H) : χ' (oldH l h)=g l*(fun i'↦χ h (p i')) := χ'.apply_symm_apply _
  have hmove (l:L) (h:H) (x:X) :
      F (l*x.1,x.2.1,ρ h x.2.2)=(f l*(F x).1,(F x).2.1,ρ' (oldH l h) (F x).2.2) := by
    refine Prod.ext (map_mul f _ _) (Prod.ext rfl (funext fun i'↦?_))
    change (g (l*x.1) i':ℂ)*((χ h (p i'):ℂ)*x.2.2 (p i'))=
      (χ' (oldH l h) i':ℂ)*((g x.1 i':ℂ)*x.2.2 (p i'))
    rw [hPhase,map_mul g]
    simp only [Pi.mul_apply,Circle.coe_mul]
    ring
  have hphys (l:L) (h:H) :
      actualBookStockFreeMonomial B l*h.val=
        actualBookStockFreeMonomial B' (f l)*(oldH l h).val := by
    have hm₀ := hMark (χ h)
    rw [χ.symm_apply_apply] at hm₀
    change _=actualBookStockFreeMonomial B' (f l)*(χ'.symm (g l*(fun i'↦χ h (p i')))).val
    rw [hm₀,hMark']
    exact actualStockMark_changes_complement B B' p he (χ h) l
  have hv (x:X) (hx:F x∈C.nativeChart.source) :
      let q:X' := (f x.1,x.2.1,r x.2.2)
      q∈C.nativeChart.source ∧ μ (C.nativeChart (F x))=μ (C.nativeChart q) := by
    let q : X' := (f x.1,x.2.1,r x.2.2)
    let h : H' := χ'.symm ((g x.1)⁻¹)
    have eq₀ : (1*(F x).1,(F x).2.1,ρ' h (F x).2.2)=q := by
      refine Prod.ext (one_mul _) (Prod.ext rfl (funext fun i'↦?_))
      change (χ' h i':ℂ)*((g x.1 i':ℂ)*x.2.2 (p i'))=x.2.2 (p i')
      have hχ : χ' h=(g x.1)⁻¹ := χ'.apply_symm_apply _
      rw [hχ,Pi.inv_apply,←mul_assoc,←Circle.coe_mul,inv_mul_cancel,Circle.coe_one,one_mul]
    have hs := C.stable (1:L') h (F x) hx
    have hm := C.equivariant (1:L') h (F x) hx
    change (1*(F x).1,(F x).2.1,ρ' h (F x).2.2)∈C.nativeChart.source at hs
    change C.nativeChart (1*(F x).1,(F x).2.1,ρ' h (F x).2.2)=_ at hm
    rw [eq₀] at hs hm
    exact ⟨hs,((congrArg μ hm).trans
      (actualOriginalMoment_invariant_of_abelian ψ η μ hμ _ _)).symm⟩
  have hcol (i:I) : actualStockPeriodExponentialJet (R (Sum.inl i))=
      actualStockPeriodExponentialJet (R' (Sum.inl (p.symm i))) := by
    rw [hRₐ,p.apply_symm_apply]
  let P := actualNativeFreeCovectorTransition R R' p hRₐ
  let C₀ : ActualStockMixedAffineChart Y B R H ρ (ContinuousLinearEquiv.refl ℝ W) (Equiv.refl I) γ ψ μ := {
    nativeChart := Q
    coframe := C.coframe.trans P
    lin := C.lin
    tail := C.tail ∘ r
    tail_smooth := C.tail_smooth.comp r.contDiff
    tail_zero := by change C.tail (r 0)=0; rw [map_zero,C.tail_zero]
    axis := by
      intro l
      apply (hSrc _).mpr
      rw [haxis]
      exact C.axis (f l)
    stable := by
      intro l h x hx
      apply (hSrc _).mpr
      rw [hmove]
      exact C.stable (f l) (oldH l h) (F x) ((hSrc x).mp hx)
    equivariant := by
      intro l h x hx
      change C.nativeChart (F (l*x.1,x.2.1,ρ h x.2.2))=
        ψ.action (actualBookStockFreeMonomial B l*h.val) (C.nativeChart (F x))
      rw [hmove,hphys]
      exact C.equivariant (f l) (oldH l h) (F x) ((hSrc x).mp hx)
    affine := by
      intro x hx
      change μ (C.nativeChart (F x))=μ (C.nativeChart (F (1,0,0)))+C.lin x.2.1+C.tail (r x.2.2)
      rw [hcenter]
      have hN := hv x ((hSrc x).mp hx)
      exact hN.2.trans (C.affine (f x.1,x.2.1,r x.2.2) hN.1)
    linear_free := by
      intro y j
      have h₁ (i':I') : C.lin y (actualBookMarkedNativeBasis R' (Sum.inl i'))=0 := by
        rw [actualBookMarkedNativeBasis_apply]
        exact C.linear_active y i'
      have h₂ : (fun j':J'↦C.lin y (actualBookMarkedNativeBasis R' (Sum.inr j')))=C.coframe y := by
        funext j'
        rw [actualBookMarkedNativeBasis_apply]
        exact C.linear_free y j'
      have h₃ := actualNativeFreeCovectorTransition_reads R R' p hRₐ (C.lin y) h₁ j
      rw [h₂,actualBookMarkedNativeBasis_apply] at h₃
      exact h₃.symm
    linear_active := by
      intro y i
      rw [hcol]
      exact C.linear_active y (p.symm i)
    tail_active := by
      intro w i
      change C.tail (r w) _= -(γ*Complex.normSq (w i))
      rw [hcol,C.tail_active]
      change -(γ*Complex.normSq (w (p (p.symm i))))=_
      rw [p.apply_symm_apply]
    }
  refine ⟨C₀,?_,?_⟩
  · change C.nativeChart.target∩(C.nativeChart.symm:M→X') ⁻¹' (univ:Set X')=C.nativeChart.target
    simp only [preimage_univ,inter_univ]
  · intro l
    change C.nativeChart (F (l,0,0))=_
    rw [haxis]

#print axioms exists_actualStockAffineChart_change_mark
end CannasHarness.Chapter28ActualStockAffineRemarking
