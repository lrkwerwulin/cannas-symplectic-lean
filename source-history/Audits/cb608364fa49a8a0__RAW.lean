import CannasHarness.Chapter17ActualKodairaThurstonTorusNativeBundle
import Mathlib.Tactic.NormNum

/-! Independent checks for a genuine nontrivial same-point gluing:
the original γ₄ lift at y₂=1/3 changes the fiber by a third of a period. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4300000

noncomputable section
open Set Function Topology
open CannasHarness.Ch17ActualKodairaThurston

namespace CannasRAW.Ch17ActualKodairaThurstonFlatTorus

def thirdPhase : Phase := ktPhaseOfBaseFiber (0,0) (0,1/3)
def thirdPhaseFourth : Phase := printedLetter (3 : Fin 4) • thirdPhase

theorem raw_third_circle_separates_zero_and_inverse :
    ktCircleProj ((1 : ℝ)/3) ≠ 0 ∧
      ktCircleProj ((1 : ℝ)/3) ≠ ktCircleProj (-(1 : ℝ)/3) := by
  constructor
  · intro h
    have h' : ktCircleProj 0 = ktCircleProj ((1 : ℝ)/3) := h.symm
    obtain ⟨n,hn⟩ := (ktCircleProj_eq_iff _ _).1 h'
    have hN : (n : ℝ) = 1/3 := by linarith only [hn]
    have hh : |(n : ℝ)| < 1 := by rw [hN]; norm_num
    have hN0 : n = 0 := Int.abs_lt_one_iff.mp (by exact_mod_cast hh)
    norm_num [hN0] at hN
  · intro h
    obtain ⟨n,hn⟩ := (ktCircleProj_eq_iff _ _).1 h
    have hN : (n : ℝ) = -(2/3) := by linarith only [hn]
    have hh : |(n : ℝ)| < 1 := by rw [hN]; norm_num
    have hN0 : n = 0 := Int.abs_lt_one_iff.mp (by exact_mod_cast hh)
    norm_num [hN0] at hN

/-- The same original quotient point has base lifts (0,0) and (0,1).
Its true fiber coordinates differ by the positive first shear, not the
identity. The two local representatives use the actual printed γ₄. -/
theorem raw_actual_fourth_transition_on_nontrivial_fiber :
    let q := ktProjection thirdPhase
    ∃ h0 : q ∈ ktBundleTotalSet (0,0), ∃ h1 : q ∈ ktBundleTotalSet (0,1),
      ktBundleProjection q = (0,0) ∧
      ktBundleFiberCoordinate (0,0) ⟨q,h0⟩ = (0,ktCircleProj (1/3)) ∧
      ktBundleFiberCoordinate (0,1) ⟨q,h1⟩ = (ktCircleProj (1/3),ktCircleProj (1/3)) ∧
      ktBundleFiberCoordinate (0,1) ⟨q,h1⟩ = ktTorusShear 1 (ktBundleFiberCoordinate (0,0) ⟨q,h0⟩) ∧
      ktBundleFiberCoordinate (0,1) ⟨q,h1⟩ ≠ ktBundleFiberCoordinate (0,0) ⟨q,h0⟩ := by
  let q := ktProjection thirdPhase
  have hEq : thirdPhaseFourth = affineDeck ⟨0,0,0,1⟩ thirdPhase := rfl
  have hb0 : ktRealBase thirdPhase = (0,0) := ktRealBase_of_parts _ _
  have hb1 : ktRealBase thirdPhaseFourth = (0,1) := by
    rw [hEq,ktRealBase_affineDeck]
    change ((0 : ℝ)+(0:ℤ),(0 : ℝ)+(1:ℤ)) = (0,1)
    norm_num
  have hz0 : thirdPhase ∈ ktBundleStrip (0,0) := by
    change ktRealBase thirdPhase ∈ ktBundleBaseBox (0,0)
    rw [hb0]
    exact ktBundleBaseBox_self _
  have hz1 : thirdPhaseFourth ∈ ktBundleStrip (0,1) := by
    change ktRealBase thirdPhaseFourth ∈ ktBundleBaseBox (0,1)
    rw [hb1]
    exact ktBundleBaseBox_self _
  let z0 : ktBundleStrip (0,0) := ⟨thirdPhase,hz0⟩
  let z1 : ktBundleStrip (0,1) := ⟨thirdPhaseFourth,hz1⟩
  have hπ : ktProjection thirdPhaseFourth = q := ktProjection_smul (printedLetter 3) thirdPhase
  have h1 : q ∈ ktBundleTotalSet (0,1) := hπ ▸ (ktBundleStripMk (0,1) z1).2
  have h0 : q ∈ ktBundleTotalSet (0,0) := (ktBundleStripMk (0,0) z0).2
  have h1' : ktBundleStripMk (0,1) z1 = (⟨q,h1⟩ : ktBundleTotalSet (0,1)) := Subtype.ext hπ
  have hRaw0 : ktBundleFiberRaw thirdPhase = (0,ktCircleProj (1/3)) := by
    rw [ktBundleFiberRaw,thirdPhase,ktRealFiber_of_parts]
    exact Prod.ext (AddCircle.coe_zero (1 : ℝ)) rfl
  have hRaw1 : ktBundleFiberRaw thirdPhaseFourth = (ktCircleProj (1/3),ktCircleProj (1/3)) := by
    rw [hEq,ktBundleFiberRaw_affineDeck,hRaw0]
    change (0+(1:ℤ) • ktCircleProj (1/3),ktCircleProj (1/3)) = _
    simp
  have hF0 : ktBundleFiberCoordinate (0,0) ⟨q,h0⟩ = (0,ktCircleProj (1/3)) :=
    (ktBundleFiberCoordinate_on_rep (0,0) z0).trans hRaw0
  have hF1 : ktBundleFiberCoordinate (0,1) ⟨q,h1⟩ = (ktCircleProj (1/3),ktCircleProj (1/3)) :=
    (congrArg (ktBundleFiberCoordinate (0,1)) h1'.symm).trans
      ((ktBundleFiberCoordinate_on_rep (0,1) z1).trans hRaw1)
  have hp0 : ktTorusProj (0,0) = ktBundleProjection q := by
    change _ = ktTorusProj (ktRealBase thirdPhase)
    rw [hb0]
  have hp1 : ktTorusProj (0,1) = ktBundleProjection q := by
    rw [← hπ]
    change _ = ktTorusProj (ktRealBase thirdPhaseFourth)
    rw [hb1]
  have hL0 : ktBundleBaseLift (0,0) (ktBundleProjection q) = (0,0) := by
    rw [← hp0]
    exact (ktBundleBaseBranch (0,0)).left_inv (ktBundleBaseBox_self (0,0))
  have hL1 : ktBundleBaseLift (0,1) (ktBundleProjection q) = (0,1) := by
    rw [← hp1]
    exact (ktBundleBaseBranch (0,1)).left_inv (ktBundleBaseBox_self (0,1))
  have hL : ktBundleBaseLift (0,1) (ktBundleProjection q) =
      ((ktBundleBaseLift (0,0) (ktBundleProjection q)).1+(0:ℤ),
       (ktBundleBaseLift (0,0) (ktBundleProjection q)).2+(1:ℤ)) := by rw [hL0,hL1]; norm_num
  have hB : ktBundleProjection q = (0,0) := hp0.symm.trans
    (Prod.ext (AddCircle.coe_zero (1 : ℝ)) (AddCircle.coe_zero (1 : ℝ)))
  refine ⟨h0,h1,hB,hF0,hF1,ktBundleFiberCoordinate_change _ _ _ h0 h1 0 1 hL,?_⟩
  rw [hF0,hF1]
  intro h
  exact raw_third_circle_separates_zero_and_inverse.1 (congrArg Prod.fst h)

theorem raw_true_torus_bundle_windows (u : KTUnitTorus) :
    ∃ U : Set KTUnitTorus, u ∈ U ∧ IsOpen U ∧ IsOpen (ktBundleProjection ⁻¹' U) ∧
      ∃ e : (ktBundleProjection ⁻¹' U : Set (Quotient (MulAction.orbitRel PrintedGamma Phase))) ≃ₜ
          U × KTUnitTorus, ∀ q, (e q).1.val = ktBundleProjection q :=
  ktBundle_has_actual_local_products u

theorem raw_native_trivializations_have_true_shear :
    let q := ktProjection thirdPhase
    (ktBundleNativeTrivialization (0,1) q).2 =
      ktTorusShear 1 (ktBundleNativeTrivialization (0,0) q).2 := by
  dsimp only
  obtain ⟨h0,h1,_,_,_,hshift,_⟩ := raw_actual_fourth_transition_on_nontrivial_fiber
  rw [ktBundleNativeTrivialization_apply_mem (0,1) h1,
    ktBundleNativeTrivialization_apply_mem (0,0) h0]
  exact hshift

#print axioms raw_third_circle_separates_zero_and_inverse
#print axioms raw_actual_fourth_transition_on_nontrivial_fiber
#print axioms raw_true_torus_bundle_windows
#print axioms raw_native_trivializations_have_true_shear

end CannasRAW.Ch17ActualKodairaThurstonFlatTorus
