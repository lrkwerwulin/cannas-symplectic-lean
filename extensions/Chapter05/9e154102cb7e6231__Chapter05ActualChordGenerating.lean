import CannasHarness.Chapter05GeneratedAreaCalculus
import CannasHarness.CodexAIGCUnnumbered05Billiards
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6000000
noncomputable section
open Set Filter Topology
open scoped ContDiff RealInnerProductSpace
namespace CannasHarness.Smooth.Ch05ActualChordGenerating
open Ch05NativeArclengthCharts Ch05OriginalChiSmoothFamily Ch05OriginalChiAnnulus
open Ch05OriginalChiCircle Ch05InwardChordHomeomorph Ch05ContinuousSpecularReturn
open Ch05NativeConvexFlight Ch05ActualSpecularReturn Ch05ArclengthReturnSmoothCharts

/-- The actual native real chart representation of the original billiard map. -/
def actualLocalReturn (K : Set ℂ) (hK : IsCompact K) (hs : StrictConvex ℝ K)
    (χ : ℝ → ℂ) (hχ : ContDiff ℝ ∞ χ) (hb : range χ = frontier K)
    (hu : ∀ a, ‖deriv χ a‖ = 1) (hp : Function.Periodic χ 1)
    (hId : BookOneTurnIdentification χ) (cutIn cutOut : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (arclengthChart cutOut).symm (chiAnnulusReturnHomeomorph K hK hs χ hχ hb hu hp hId (arclengthChart cutIn z))

theorem chordComponent_of_actual_direction (χ : ℝ → ℂ) (x y : ℝ) (v u : ℂ)
    (hd : unitDirection (χ x) (χ y) = v) :
    ch05ChordComponent χ x y u = inner ℝ v u := by
  rw [← hd]
  unfold ch05ChordComponent unitDirection
  rw [real_inner_smul_left, norm_sub_rev, div_eq_inv_mul]

/-- The TRUE native return satisfies both corrected negative-chord
generating components. No generating relation, twist, or selected
arrival parameter is assumed; all come from actual first flight and
actual specular reflection on the full original chi boundary. -/
theorem actual_local_return_chord_components
    (K : Set ℂ) (hK : IsCompact K) (hs : StrictConvex ℝ K)
    (χ : ℝ → ℂ) (hχ : ContDiff ℝ ∞ χ) (hb : range χ = frontier K)
    (hu : ∀ a, ‖deriv χ a‖ = 1) (hp : Function.Periodic χ 1)
    (hId : BookOneTurnIdentification χ) (ci co : ℝ) (z : ℝ × ℝ)
    (hz : z ∈ (arclengthChart ci).source)
    (ht : chiAnnulusReturnHomeomorph K hK hs χ hχ hb hu hp hId (arclengthChart ci z) ∈ (arclengthChart co).target) :
    χ z.1 ≠ χ (actualLocalReturn K hK hs χ hχ hb hu hp hId ci co z).1 ∧
      ch05ChordComponent χ z.1 (actualLocalReturn K hK hs χ hχ hb hu hp hId ci co z).1 (deriv χ z.1) = z.2 ∧
      ch05ChordComponent χ z.1 (actualLocalReturn K hK hs χ hχ hb hu hp hId ci co z).1
        (deriv χ (actualLocalReturn K hK hs χ hχ hb hu hp hId ci co z).1) =
          (actualLocalReturn K hK hs χ hχ hb hu hp hId ci co z).2 := by
  let H := chiAnnulusHomeomorph K hK hs χ hχ hb hu hp hId
  let A := chiAnnulusReturnHomeomorph K hK hs χ hχ hb hu hp hId
  let S := originalInputPhase K hK hs χ hχ hb hu hp
  let L := actualLocalReturn K hK hs χ hχ hb hu hp hId ci co z
  have hα : z.2 ∈ Ioo (-1 : ℝ) 1 := by rw [arclengthChart_source] at hz; exact hz.2
  have hLs : L ∈ (arclengthChart co).source := (arclengthChart co).map_target ht
  have hβ : L.2 ∈ Ioo (-1 : ℝ) 1 := by rw [arclengthChart_source] at hLs; exact hLs.2
  have hin : H.symm (arclengthChart ci z) = S z := by
    rw [arclengthChart_apply _ z hα]
    exact (originalInputPhase_eq_chi_inverse K hK hs χ hχ hb hu hp hId z hα).symm
  have hout : A (arclengthChart ci z) = ((L.1 : AddCircle (1 : ℝ)), ⟨L.2, hβ⟩) := by
    rw [← (arclengthChart co).right_inv ht]
    exact arclengthChart_apply co L hβ
  have hphase : H.symm (A (arclengthChart ci z)) = billiardReturnHomeomorph K hK hs χ hχ hb hu hp (S z) := by
    change H.symm (H (billiardReturnHomeomorph K hK hs χ hχ hb hu hp (H.symm (arclengthChart ci z)))) = _
    rw [Homeomorph.symm_apply_apply, hin]
  have hpχ : (H.symm (A (arclengthChart ci z))).1.1 = χ L.1 := by
    rw [hout]
    exact congrArg Prod.fst (chiAnnulus_inverse_at_parameter K hK hs χ hχ hb hu hp hId L.1 ⟨L.2, hβ⟩)
  have ha : χ L.1 = exitPoint K hK hs (S z) :=
    hpχ.symm.trans ((congrArg (fun q : InwardPhase K => q.1.1) hphase).trans
      (billiardReturn_position K hK hs χ hχ hb hu (S z)))
  have hxpos : (S z).1.1 = χ z.1 := congrArg Prod.fst (originalInputPhase_pair K hK hs χ hχ hb hu hp z)
  have hn := position_ne_exit K hK hs (S z)
  rw [hxpos, ← ha] at hn
  have hd : unitDirection (χ z.1) (χ L.1) = (S z).1.2 := by
    have hd := (exit_spec K hK hs (S z)).direction
    change unitDirection (S z).1.1 (exitPoint K hK hs (S z)) = (S z).1.2 at hd
    rwa [← ha, hxpos] at hd
  have hin' : H (S z) = arclengthChart ci z := by rw [← hin, Homeomorph.apply_symm_apply]
  have hi := (chiAnnulus_forward_at_parameter K hK hs χ hχ hb hu hp hId (S z) z.1 hxpos.symm).2
  rw [hin', arclengthChart_apply _ z hα] at hi
  have ha' : χ L.1 = exitPoint K hK hs (H.symm (arclengthChart ci z)) := by rw [hin]; exact ha
  have ho := (chiAnnulusReturn_coordinates K hK hs χ hχ hb hu hp hId (arclengthChart ci z) L.1 ha').2
  rw [hin, hout] at ho
  refine ⟨hn, ?_, ?_⟩
  · exact (chordComponent_of_actual_direction χ z.1 L.1 _ _ hd).trans hi.symm
  · exact (chordComponent_of_actual_direction χ z.1 L.1 _ _ hd).trans ho.symm

#print axioms chordComponent_of_actual_direction
#print axioms actual_local_return_chord_components
end CannasHarness.Smooth.Ch05ActualChordGenerating
