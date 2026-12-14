import CannasHarness.Chapter30ActualFreeNativePrincipalProjection
import CannasHarness.Chapter30ActualFreeOriginalQuotientForm

/-! Exact signed equality of the two differential forms on the
whole original free regular level, including every vertical and
mixed tangent tuple. We transport the actual product pullback
along its surjective genuine native level jets. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5900000
noncomputable section
open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualFreeOriginalReduction
open Ch30ActualBetaBorelGluing Ch30ActualCrossWindow Ch30ActualSliceLevelAtlas Ch30ActualPhaseHaar
open Ch30ActualCoarseBetaAgreement
open CannasHarness.Chapter29StandardCircleProductManifold

section Jet
variable {A B X Y : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  [TopologicalSpace X] [ChartedSpace A X] [TopologicalSpace Y] [ChartedSpace B Y]

theorem actual_free_form_eq_of_surjective_jet {k : ℕ} (f : X→Y) (x : X)
    (h : Surjective (mfderiv 𝓘(ℝ,A) 𝓘(ℝ,B) f x : A→L[ℝ]B))
    (α β : Form B Y k)
    (hEq : Form.pullback (E:=A) f α x=Form.pullback (E:=A) f β x) :
    α (f x)=β (f x) := by
  apply ContinuousAlternatingMap.ext
  intro v
  choose u hu using fun i : Fin k=>h (v i)
  have he := congrArg (fun T : A [⋀^Fin k]→L[ℝ]ℝ=>T u) hEq
  change α (f x) (fun i=>mfderiv 𝓘(ℝ,A) 𝓘(ℝ,B) f x (u i)) =
    β (f x) (fun i=>mfderiv 𝓘(ℝ,A) 𝓘(ℝ,B) f x (u i)) at he
  simpa only [hu] using he
end Jet

attribute [local instance] ActualOriginalCoarseBetaWindow.normedModel
  ActualOriginalCoarseBetaWindow.realModel ActualOriginalCoarseBetaWindow.finiteModel
  ActualOriginalCoarseBetaWindow.topSlice ActualOriginalCoarseBetaWindow.chartSlice
  ActualOriginalCoarseBetaWindow.smoothSlice ActualOriginalCoarseBetaWindow.hausdorffSlice
  ActualOriginalCoarseBetaWindow.finiteH ActualOriginalCoarseBetaWindow.actionH

variable {I : Type} [Fintype I] {M : Type*} {n : ℕ}
  [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*n)) M]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ M] [T2Space M]
local notation "D" => CircleProductModel I
local notation "G" => (I→Circle)
local notation "TD" => (D→L[ℝ]ℝ)
local notation "ES" => RealCoordinates (2*n)
local notation "EL" => ActualStandardLevelCoordinates ES TD
local notation "EF" => RealCoordinates (2*actualFreeReducedHalfDimension I n)
local notation "IS" => 𝓘(ℝ,ES)
local notation "IL" => 𝓘(ℝ,EL)
local notation "IF" => 𝓘(ℝ,EF)
local notation "ID" => 𝓘(ℝ,D)
local instance chapter30ActualFreeNativePrincipalPullbackCircleCharts : ChartedSpace D G := standardCircleProductChartedSpace I
local notation "hᵐ" => (actualStockPhaseMulSmooth (I:=I))
variable {ψ : SmoothAction (CircleProductModel I) (I→Circle) (RealCoordinates (2*n)) M}
  {w : SymplecticForm (RealCoordinates (2*n)) M} {μ : M→(CircleProductModel I→L[ℝ]ℝ)}
  (hμ : IsMomentMap ψ w μ) (c : CircleProductModel I→L[ℝ]ℝ)
local notation "L" => ActualNativeFixedLevel μ c
local notation "Q" => ActualOriginalLiteralMomentOrbitSpace μ hμ c
local notation "p" => actualOriginalLiteralFixedLevelOrbitClass μ hμ c

variable (hω : ψ.IsSymplectic w)
  (hR : ∀ x : ActualNativeFixedLevel μ c,
    Surjective (mfderiv 𝓘(ℝ,RealCoordinates (2*n)) 𝓘(ℝ,CircleProductModel I→L[ℝ]ℝ) μ x.val :
      RealCoordinates (2*n)→L[ℝ](CircleProductModel I→L[ℝ]ℝ)))
  (hFree : ∀ x : ActualNativeFixedLevel μ c,ψ.stabilizer x.val=⊥)

namespace ActualFreeOriginalQuotientPatch
variable (P : ActualFreeOriginalQuotientPatch hμ c)
local notation "LP" => P.val.window.Level μ c
local notation "EP" => ActualStandardLevelCoordinates P.val.model TD
local notation "IP" => 𝓘(ℝ,EP)
local notation "IX" => 𝓘(ℝ,D×EP)

/-- Exact lower tensor identity at a physical phase-and-slice
point above the genuine original quotient carrier. -/
theorem fullLevelMap_reduced_pullback (t : G×LP) (ht : t.2∈P.val.carrier) :
    letI := actualOriginalRegularLevelChartedSpace hμ c hR
    letI := actualFreeOriginalQuotientChartedSpace hμ c hω hR hFree
    letI := actual_free_original_quotient_isManifold hμ c hω hR hFree
    Form.pullback (E:=EL) (F:=EF) p (actualFreeOriginalReducedSymplectic hμ c hω hR hFree).form (P.fullLevelMap t).val =
      Form.pullback (E:=EL) (F:=ES) (Subtype.val : L→M) w.form (P.fullLevelMap t).val := by
  letI := actualOriginalRegularLevelChartedSpace hμ c hR
  letI := actual_original_regular_level_isManifold hμ c hR
  letI := actualFreeOriginalQuotientChartedSpace hμ c hω hR hFree
  letI := actual_free_original_quotient_isManifold hμ c hω hR hFree
  letI := P.val.window.levelChart μ c hμ hᵐ
  letI := P.val.window.levelIsManifold μ c hμ hᵐ
  letI : ChartedSpace (D×EP) (G×LP) := prodChartedSpace D G EP LP
  let F : G×LP→L := fun x=>(P.fullLevelMap x).val
  let e := P.fullLevelDiffeomorph hR
  let a := P.val.window.originalOrbitAnchor μ hμ c
  let b : G×LP→LP := Prod.snd
  let i : L→M := Subtype.val
  let ωred := actualFreeOriginalReducedSymplectic hμ c hω hR hFree
  let β := actualOriginalWindowBeta hω μ hμ hᵐ P.val.window c
  have hF : IsLocalDiffeomorph IX IL ∞ F := by
    rw [modelWithCornersSelf_prod]
    intro x
    exact (e.isLocalDiffeomorph x).comp IL L (actual_free_native_open_val_localDiff (E:=EL) P.fullLevelImage (e x))
  have hFt : MDifferentiableAt IX IL F t := (hF t).mdifferentiableAt (by simp)
  have hJ : Surjective (mfderiv IX IL F t : (D×EP)→L[ℝ]EL) :=
    ((hF t).mfderivToContinuousLinearEquiv (by simp)).surjective
  have hp : MDifferentiableAt IL IF p (F t) :=
    ((actual_original_free_principal_projection_smooth hμ c hω hR hFree) (F t)).mdifferentiableAt (by simp)
  have hi : MDifferentiableAt IL IS i (F t) :=
    ((actual_original_regular_level_inclusion_smooth hμ c hR) (F t)).mdifferentiableAt (by simp)
  have ha : MDifferentiableAt IP IF a t.2 :=
    (P.orbitAnchor_localDiffAt_of_mem hμ c hω hR hFree t.2 ht).mdifferentiableAt (by simp)
  have hb' : ContMDiff IX IP ∞ b := by rw [modelWithCornersSelf_prod]; exact contMDiff_snd
  have hb : MDifferentiableAt IX IP b t := (hb' t).mdifferentiableAt (by simp)
  have hpa : p∘F=a∘b := funext P.fullLevelMap_class
  have hiF : i∘F=P.val.window.levelProductAnchor μ c := funext P.fullLevelMap_val
  have hSlice : Form.pullback (E:=EP) (F:=EF) a ωred.form t.2=β.form t.2 :=
    P.reducedSymplectic_pullback_at hμ c hω hR hFree t.2 ht
  have hProd := congrFun (P.val.window.canonical_level_symplectic_and_product μ c hμ hᵐ hω).2.2 t
  change Form.pullback (E:=D×EP) (P.val.window.levelProductAnchor μ c) w.form t=
    Form.pullback (E:=D×EP) b β.form t at hProd
  apply actual_free_form_eq_of_surjective_jet F t hJ
  calc
    _=Form.pullback (E:=D×EP) (p∘F) ωred.form t :=
      (actual_free_form_pullback_comp_at hFt hp ωred.form).symm
    _=Form.pullback (E:=D×EP) (a∘b) ωred.form t :=
      congrArg (fun g : G×LP→Q=>Form.pullback (E:=D×EP) g ωred.form t) hpa
    _=Form.pullback (E:=D×EP) b (Form.pullback (E:=EP) (F:=EF) a ωred.form) t :=
      actual_free_form_pullback_comp_at hb ha ωred.form
    _=Form.pullback (E:=D×EP) b β.form t :=
      congrArg (fun B : EP [⋀^Fin 2]→L[ℝ]ℝ=>
        B.compContinuousLinearMap (mfderiv IX IP b t)) hSlice
    _=Form.pullback (E:=D×EP) (P.val.window.levelProductAnchor μ c) w.form t := hProd.symm
    _=Form.pullback (E:=D×EP) (i∘F) w.form t :=
      congrArg (fun g : G×LP→M=>Form.pullback (E:=D×EP) g w.form t) hiF.symm
    _=Form.pullback (E:=D×EP) F (Form.pullback (E:=EL) (F:=ES) i w.form) t :=
      actual_free_form_pullback_comp_at hFt hi w.form

end ActualFreeOriginalQuotientPatch

/-- The actual smooth principal quotient pulls its reduced
symplectic form back to the actual ambient restriction, on
every actual native tangent vector of the literal original level. -/
theorem actual_original_free_principal_level_reduced_pullback :
    letI := actualOriginalRegularLevelChartedSpace hμ c hR
    letI := actualFreeOriginalQuotientChartedSpace hμ c hω hR hFree
    letI := actual_free_original_quotient_isManifold hμ c hω hR hFree
    Form.pullback (E:=EL) (F:=EF) p (actualFreeOriginalReducedSymplectic hμ c hω hR hFree).form =
      Form.pullback (E:=EL) (F:=ES) (Subtype.val : L→M) w.form := by
  letI := actualOriginalRegularLevelChartedSpace hμ c hR
  letI := actualFreeOriginalQuotientChartedSpace hμ c hω hR hFree
  letI := actual_free_original_quotient_isManifold hμ c hω hR hFree
  funext z
  let P := actualFreeOriginalQuotientPatchAt hμ c hω hR hFree (p z)
  let x : P.originalPrincipalWindow := ⟨z,actual_free_original_principal_patchAt_contains hμ c hω hR hFree z⟩
  obtain ⟨t,ht⟩ := P.phaseCarrierMap_bijective.2 x
  have he : (P.fullLevelMap (t.1,t.2.val)).val=z :=
    congrArg (Subtype.val : P.originalPrincipalWindow→L) ht
  exact he ▸ P.fullLevelMap_reduced_pullback hμ c hω hR hFree (t.1,t.2.val) t.2.property

#print axioms actual_free_form_eq_of_surjective_jet
#print axioms ActualFreeOriginalQuotientPatch.fullLevelMap_reduced_pullback
#print axioms actual_original_free_principal_level_reduced_pullback
end CannasHarness.Smooth.Ch30ActualFreeOriginalReduction
