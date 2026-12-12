import CannasHarness.Chapter11ViterboPositiveSpectralComplementBound
import CannasHarness.Chapter11ViterboActualFenchelHamiltonianCorrespondence
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-! The original native L² integral pairing supplies the Hilbert structure
on the same normed L² carrier, not on a substitute space. The genuine
compact periodic inverse has the positive spectral decomposition; its
true Fenchel dual action is strongly convex along the complement. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 75000000
set_option synthInstance.maxHeartbeats 450000

noncomputable section
open Set Function Filter Topology MeasureTheory Module End
open scoped RealInnerProductSpace ContDiff NNReal ENNReal

namespace CannasHarness.Smooth.Ch11ViterboActualNativePositiveSpectralSplit
open Ch11ViterboPositiveSpectralSplit Ch11ViterboPositiveSpectralComplementBound
open Ch11ViterboActualPeriodicLpRepresentative Ch11ViterboActualLpEndomorphism
open Ch11ViterboActualLpCompactSymmetric Ch11ViterboActualLpDualQuadratic
open Ch11ViterboActualNativeDualAction Ch11ViterboActualFenchelConjugate
open Ch11ViterboActualFenchelHamiltonianCorrespondence Ch11ViterboActualLpIntegralPotential
open Ch11ViterboActualShiftedGradientInverse

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The L² operation is intentionally local, avoiding a competing
global instance with the official library's separate L²-space module. -/
@[reducible] def actualViterboNativeLpInnerProductSpace (T : ℝ) :
    InnerProductSpace ℝ (ActualViterboLpForcing E T) where
  toNormedSpace := inferInstance
  inner := actualViterboLpPairing T
  norm_sq_eq_re_inner u := (actual_viterbo_native_pairing_self T u).symm
  conj_inner_symm u v := actual_viterbo_Lp_pairing_comm T v u
  add_left u v w := by
    have h := (actualViterboLpPairingBilinear (E:=E) T).map_add u v
    exact congrArg (fun A : ActualViterboLpForcing E T→ₗ[ℝ]ℝ=>A w) h
  smul_left u v r := by
    have h := (actualViterboLpPairingBilinear (E:=E) T).map_smul r u
    exact congrArg (fun A : ActualViterboLpForcing E T→ₗ[ℝ]ℝ=>A v) h

def actualViterboLpSpectralComplement (T : ℝ)
    (G : Submodule ℝ (ActualViterboLpForcing E T)) :
    Submodule ℝ (ActualViterboLpForcing E T) :=
  letI := actualViterboNativeLpInnerProductSpace (E:=E) T
  Gᗮ

theorem actual_viterbo_lp_spectral_complement_mem (T : ℝ)
    (G : Submodule ℝ (ActualViterboLpForcing E T)) (v : ActualViterboLpForcing E T) :
    v∈actualViterboLpSpectralComplement T G ↔
      ∀ w∈G,actualViterboLpPairing T w v=0 := Iff.rfl

variable [CompleteSpace E]

theorem actual_viterbo_native_lp_spectral_complement_complete (T : ℝ)
    (G : Submodule ℝ (ActualViterboLpForcing E T)) :
    CompleteSpace (actualViterboLpSpectralComplement T G) := by
  letI := actualViterboNativeLpInnerProductSpace (E:=E) T
  change CompleteSpace Gᗮ
  infer_instance

theorem actual_viterbo_native_lp_selfAdjoint (J : E→L[ℝ]E) (hJ : ∀v,J (J v)=-v)
    (hJi : ∀v,‖J v‖=‖v‖) (k T : ℝ) (hT : 0≤T)
    (hn : ∀m : ℤ,(m:ℝ)*(2*Real.pi)≠k*T) :
    letI := actualViterboNativeLpInnerProductSpace (E:=E) T
    IsSelfAdjoint (actualViterboLpEndomorphism J k T hT) := by
  letI := actualViterboNativeLpInnerProductSpace (E:=E) T
  exact ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
    (actual_viterbo_Lp_compact_endomorphism_pairing_symmetric J hJ hJi k T hT hn)

theorem actual_viterbo_native_positive_spectral_split [FiniteDimensional ℝ E]
    (J : E→L[ℝ]E) (hJ : ∀v,J (J v)=-v) (hJi : ∀v,‖J v‖=‖v‖)
    (k T : ℝ) (hT : 0≤T) (hn : ∀m : ℤ,(m:ℝ)*(2*Real.pi)≠k*T)
    {ε : ℝ} (he : 0<ε) :
    let K := actualViterboLpEndomorphism J k T hT
    let G := viterboPositiveSpectralSpace K ε
    let W := actualViterboLpSpectralComplement T G
    FiniteDimensional ℝ G ∧ IsCompl G W ∧
      (∀u∈G,K u∈G) ∧ (∀u∈W,K u∈W) ∧
      (∀u∈W,actualViterboLpPairing T (K u) u≤ε*‖u‖^2) := by
  letI := actualViterboNativeLpInnerProductSpace (E:=E) T
  let K := actualViterboLpEndomorphism J k T hT
  let G := viterboPositiveSpectralSpace K ε
  let W := actualViterboLpSpectralComplement T G
  have hS : K.IsSymmetric :=
    actual_viterbo_Lp_compact_endomorphism_pairing_symmetric J hJ hJi k T hT hn
  have hK : IsCompactOperator K := actual_viterbo_Lp_endomorphism_compact J k T hT
  haveI hF : FiniteDimensional ℝ G := viterbo_positive_spectral_space_finite_dimensional K hK hS he
  haveI hC : CompleteSpace G := G.closed_of_finiteDimensional.completeSpace_coe
  change FiniteDimensional ℝ G ∧ IsCompl G W ∧
      (∀u∈G,K u∈G) ∧ (∀u∈W,K u∈W) ∧
      (∀u∈W,actualViterboLpPairing T (K u) u≤ε*‖u‖^2)
  exact ⟨hF,G.isCompl_orthogonal,
    fun _ hu=>viterbo_positive_spectral_space_le_of_commute K ε K.toLinearMap (fun _=>rfl) hu,
    fun _ hu=>viterbo_positive_spectral_complement_invariant K hS ε hu,
    fun _ hu=>viterbo_positive_spectral_complement_quadratic_bound K hK hS he hu⟩

omit [CompleteSpace E] in
theorem actual_viterbo_native_dual_quadratic_expand (T : ℝ)
    (K : ActualViterboLpForcing E T→L[ℝ]ActualViterboLpForcing E T)
    (hS : ∀u v, actualViterboLpPairing T (K u) v=actualViterboLpPairing T u (K v))
    (u v : ActualViterboLpForcing E T) :
    actualViterboDualQuadratic T K (u+v)=actualViterboDualQuadratic T K u-
      actualViterboLpPairing T (K u) v-(1/2:ℝ)*actualViterboLpPairing T (K v) v := by
  let B := actualViterboLpPairingBilinear (E:=E) T
  have hCross : B (K v) u=B (K u) v := by
    change actualViterboLpPairing T (K v) u=actualViterboLpPairing T (K u) v
    rw [hS,actual_viterbo_Lp_pairing_comm T v (K u)]
  change -(1/2:ℝ)*B (K (u+v)) (u+v)= -(1/2:ℝ)*B (K u) u-B (K u) v-(1/2:ℝ)*B (K v) v
  simp only [map_add,LinearMap.add_apply,hCross]
  ring

theorem actual_viterbo_native_dual_support_on_spectral_complement [FiniteDimensional ℝ E]
    (J : E→L[ℝ]E) (hJ : ∀v,J (J v)=-v) (hJi : ∀v,‖J v‖=‖v‖)
    {L k : ℝ≥0} (hBk : L<k) (T : ℝ) (hT : 0≤T)
    (hn : ∀m : ℤ,(m:ℝ)*(2*Real.pi)≠(k:ℝ)*T)
    (H : E→ℝ) (p : E→E) (hH : ∀x,HasFDerivAt H (innerSL ℝ (p x)) x)
    (hL : LipschitzWith L p) {ε : ℝ} (he : 0<ε)
    (u v : ActualViterboLpForcing E T)
    (hv : v∈actualViterboLpSpectralComplement T
      (viterboPositiveSpectralSpace (actualViterboLpEndomorphism J (k:ℝ) T hT) ε)) :
    let Ψ := actualViterboNativeDualAction J (k:ℝ) T hT (actualViterboFenchelDual k H)
    Ψ u+(fderiv ℝ Ψ u) v+(1/(2*((k:ℝ)+(L:ℝ)))-ε/2)*‖v‖^2≤Ψ (u+v) := by
  let K := actualViterboLpEndomorphism J (k:ℝ) T hT
  let G := actualViterboFenchelDual k H
  let Ψ := actualViterboNativeDualAction J (k:ℝ) T hT G
  let N := actualViterboNativeLpGradient T (actualViterboShiftInverse hBk p hL)
    (actual_viterbo_shift_inverse_lipschitz hBk p hL)
  let C : ℝ := 1/(2*((k:ℝ)+(L:ℝ)))
  let B := actualViterboLpPairingCLM (E:=E) T
  have hD : fderiv ℝ Ψ u=B (N u-K u) :=
    (actual_viterbo_constructed_fenchel_dual_hasFDerivAt J hJ hJi hBk T hT hn H p hH hL u).fderiv
  have hS := actual_viterbo_Lp_compact_endomorphism_pairing_symmetric J hJ hJi (k:ℝ) T hT hn
  have hO := (actual_viterbo_native_positive_spectral_split J hJ hJi (k:ℝ) T hT hn he).2.2.2.2 v hv
  have hP := actual_viterbo_fenchel_integral_strong_support hBk T H p hH hL u v
  have hQ := actual_viterbo_native_dual_quadratic_expand T K hS u v
  change Ψ u+fderiv ℝ Ψ u v+(C-ε/2)*‖v‖^2≤Ψ (u+v)
  rw [hD,map_sub]
  change
    actualViterboDualQuadratic T K u+actualViterboIntegralPotential T G u+
      (actualViterboLpPairing T (N u) v-actualViterboLpPairing T (K u) v)+(C-ε/2)*‖v‖^2≤
    actualViterboDualQuadratic T K (u+v)+actualViterboIntegralPotential T G (u+v)
  change actualViterboLpPairing T (K v) v≤ε*‖v‖^2 at hO
  change actualViterboIntegralPotential T G u+actualViterboLpPairing T (N u) v+
      C*‖v‖^2≤actualViterboIntegralPotential T G (u+v) at hP
  linarith only [hP,hQ,hO]

#print axioms actual_viterbo_native_lp_selfAdjoint
#print axioms actual_viterbo_native_positive_spectral_split
#print axioms actual_viterbo_native_dual_support_on_spectral_complement
end CannasHarness.Smooth.Ch11ViterboActualNativePositiveSpectralSplit
