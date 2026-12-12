import CannasHarness.Chapter05ActualCollisionTimeSmooth
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter Topology
open scoped ContDiff RealInnerProductSpace
namespace CannasHarness.Smooth.Ch05OriginalChiSmoothFamily
open Ch05ActualSpecularReturn Ch05InwardChordHomeomorph Ch05CanonicalInwardNormal
open Ch05OriginalChiOrientation Ch05OriginalChiAnnulus Ch05OriginalChiCircle
open Ch05ActualAnnulusPhase Ch05PhaseProductHomeomorph Ch05ActualCollisionTimeSmooth

/-- A total legal tangential state. The fallback is used only outside
the book's OPEN strip; no smoothness there is claimed. -/
def safeTangential (a : ℝ) : TangentialInterval :=
  if h : a ∈ Ioo (-1 : ℝ) 1 then ⟨a, h⟩ else ⟨0, by norm_num⟩

theorem safeTangential_of_mem (a : ℝ) (ha : a ∈ Ioo (-1 : ℝ) 1) :
    (safeTangential a).1 = a := by simp [safeTangential, ha]

/-- The actual canonical inward normal along the original arclength
curve is C-infinity. Its original metric-normalization formula is used,
not an assumed smooth boundary normal. -/
theorem original_normal_contDiff (K : Set ℂ) (hK : IsCompact K) (hs : StrictConvex ℝ K)
    (χ : ℝ → ℂ) (hχ : ContDiff ℝ ∞ χ) (hb : range χ = frontier K)
    (hu : ∀ a, ‖deriv χ a‖ = 1) (hp : Function.Periodic χ 1)
    (c : ℂ) (hc : c ∈ interior K) :
    ContDiff ℝ ∞ (fun a => inwardNormal K χ hb c (originalBoundaryPoint K χ hb a)) := by
  have hd : ContDiff ℝ ∞ (deriv χ) := (contDiff_infty_iff_deriv.mp hχ).2
  have hm : ContDiff ℝ ∞ (fun a => c - χ a) := contDiff_const.sub hχ
  have hraw : ContDiff ℝ ∞ (fun a => normalRaw K χ hb c (originalBoundaryPoint K χ hb a)) := by
    have hf := hm.sub ((hm.inner ℝ hd).smul hd)
    convert hf using 1
    funext a
    rw [normalRaw_eq_projection]
    rw [original_tangent_at_any_parameter K hK.isClosed hs χ hχ hb hu hp c hc _ a rfl]
    rfl
  have hnz (a : ℝ) : normalRaw K χ hb c (originalBoundaryPoint K χ hb a) ≠ 0 :=
    normalRaw_ne_zero K hK.isClosed hs χ hχ hb hu c hc _
  exact ((hraw.norm ℝ hnz).inv (fun a => norm_ne_zero_iff.mpr (hnz a))).smul hraw

/-- Original arclength/tangential input interpreted as a TRUE inward
physical state. This does not assume smoothness of a preexisting chart. -/
def originalInputPhase (K : Set ℂ) (hK : IsCompact K) (hs : StrictConvex ℝ K)
    (χ : ℝ → ℂ) (hχ : ContDiff ℝ ∞ χ) (hb : range χ = frontier K)
    (hu : ∀ a, ‖deriv χ a‖ = 1) (hp : Function.Periodic χ 1) (z : ℝ × ℝ) : InwardPhase K :=
  (originalFrameProductHomeomorph K hK.isClosed hs χ hχ hb hu hp
    (interiorPoint K hK.isClosed hs χ hb hu) (interiorPoint_mem K hK.isClosed hs χ hb hu)).symm
      (originalBoundaryPoint K χ hb z.1, safeTangential z.2)

theorem originalInputPhase_pair (K : Set ℂ) (hK : IsCompact K) (hs : StrictConvex ℝ K)
    (χ : ℝ → ℂ) (hχ : ContDiff ℝ ∞ χ) (hb : range χ = frontier K)
    (hu : ∀ a, ‖deriv χ a‖ = 1) (hp : Function.Periodic χ 1) (z : ℝ × ℝ) :
    (originalInputPhase K hK hs χ hχ hb hu hp z).1 =
      (χ z.1, (safeTangential z.2).1 • deriv χ z.1 + Real.sqrt (1 - (safeTangential z.2).1 ^ 2) •
        inwardNormal K χ hb (interiorPoint K hK.isClosed hs χ hb hu) (originalBoundaryPoint K χ hb z.1)) :=
  originalFrame_inverse_velocity K hK.isClosed hs χ hχ hb hu hp
    (interiorPoint K hK.isClosed hs χ hb hu) (interiorPoint_mem K hK.isClosed hs χ hb hu)
    _ (safeTangential z.2) z.1 rfl

theorem originalInputPhase_position_contDiff (K : Set ℂ) (hK : IsCompact K) (hs : StrictConvex ℝ K)
    (χ : ℝ → ℂ) (hχ : ContDiff ℝ ∞ χ) (hb : range χ = frontier K)
    (hu : ∀ a, ‖deriv χ a‖ = 1) (hp : Function.Periodic χ 1) :
    ContDiff ℝ ∞ (fun z : ℝ × ℝ => (originalInputPhase K hK hs χ hχ hb hu hp z).1.1) := by
  have he : (fun z : ℝ × ℝ => (originalInputPhase K hK hs χ hχ hb hu hp z).1.1) = fun z => χ z.1 := by
    funext z; exact congrArg Prod.fst (originalInputPhase_pair K hK hs χ hχ hb hu hp z)
  rw [he]
  exact hχ.comp contDiff_fst

/-- TRUE velocity smoothness in the original open (s,alpha) strip. No
positive curvature, smooth-normal, or smooth-input-family premise. -/
theorem originalInputPhase_velocity_contDiffAt (K : Set ℂ) (hK : IsCompact K) (hs : StrictConvex ℝ K)
    (χ : ℝ → ℂ) (hχ : ContDiff ℝ ∞ χ) (hb : range χ = frontier K)
    (hu : ∀ a, ‖deriv χ a‖ = 1) (hp : Function.Periodic χ 1)
    (z : ℝ × ℝ) (hz : z.2 ∈ Ioo (-1 : ℝ) 1) :
    ContDiffAt ℝ ∞ (fun y : ℝ × ℝ => (originalInputPhase K hK hs χ hχ hb hu hp y).1.2) z := by
  let c := interiorPoint K hK.isClosed hs χ hb hu
  have hc : c ∈ interior K := interiorPoint_mem K hK.isClosed hs χ hb hu
  have hd : ContDiff ℝ ∞ (deriv χ) := (contDiff_infty_iff_deriv.mp hχ).2
  have hn := original_normal_contDiff K hK hs χ hχ hb hu hp c hc
  have hpos : 0 < 1 - z.2 ^ 2 := by
    nlinarith [mul_pos (sub_pos.mpr hz.2) (show 0 < z.2 + 1 by linarith [hz.1])]
  have hsqrt : ContDiffAt ℝ ∞ (fun y : ℝ × ℝ => Real.sqrt (1 - y.2 ^ 2)) z :=
    (contDiffAt_const.sub (contDiffAt_snd.pow 2)).sqrt (ne_of_gt hpos)
  have hv : ContDiffAt ℝ ∞ (fun y : ℝ × ℝ => y.2 • deriv χ y.1 +
      Real.sqrt (1 - y.2 ^ 2) • inwardNormal K χ hb c (originalBoundaryPoint K χ hb y.1)) z :=
    (contDiffAt_snd.smul (hd.comp contDiff_fst).contDiffAt).add
      (hsqrt.smul (hn.comp contDiff_fst).contDiffAt)
  apply hv.congr_of_eventuallyEq
  have hstrip : ∀ᶠ y : ℝ × ℝ in 𝓝 z, y.2 ∈ Ioo (-1 : ℝ) 1 :=
    continuous_snd.continuousAt (isOpen_Ioo.mem_nhds hz)
  filter_upwards [hstrip] with y hy
  have he := congrArg (fun q : ℂ × ℂ => q.2) (originalInputPhase_pair K hK hs χ hχ hb hu hp y)
  simpa only [safeTangential_of_mem _ hy] using he

/-- The literal original chi annulus inverse agrees with the constructed
physical family on the strip. One-turn identification is kept explicit. -/
theorem originalInputPhase_eq_chi_inverse (K : Set ℂ) (hK : IsCompact K) (hs : StrictConvex ℝ K)
    (χ : ℝ → ℂ) (hχ : ContDiff ℝ ∞ χ) (hb : range χ = frontier K)
    (hu : ∀ a, ‖deriv χ a‖ = 1) (hp : Function.Periodic χ 1)
    (hId : BookOneTurnIdentification χ) (z : ℝ × ℝ) (hz : z.2 ∈ Ioo (-1 : ℝ) 1) :
    originalInputPhase K hK hs χ hχ hb hu hp z =
      (chiAnnulusHomeomorph K hK hs χ hχ hb hu hp hId).symm ((z.1 : AddCircle (1 : ℝ)), ⟨z.2, hz⟩) := by
  apply Subtype.ext
  rw [originalInputPhase_pair, chiAnnulus_inverse_at_parameter, safeTangential_of_mem _ hz]

/-- Actual first time and arrival point are now smooth in the ORIGINAL
literal arclength/tangential inputs, not merely along a postulated smooth family. -/
theorem original_chi_actual_collision_contDiffAt (K : Set ℂ) (hK : IsCompact K) (hs : StrictConvex ℝ K)
    (χ : ℝ → ℂ) (hχ : ContDiff ℝ ∞ χ) (hb : range χ = frontier K)
    (hu : ∀ a, ‖deriv χ a‖ = 1) (hp : Function.Periodic χ 1)
    (hId : BookOneTurnIdentification χ) (z : ℝ × ℝ) (hz : z.2 ∈ Ioo (-1 : ℝ) 1) :
    ContDiffAt ℝ ∞ (fun y => Ch05InwardChordHomeomorph.exitDuration K hK hs (originalInputPhase K hK hs χ hχ hb hu hp y)) z ∧
    ContDiffAt ℝ ∞ (fun y => Ch05InwardChordHomeomorph.exitPoint K hK hs (originalInputPhase K hK hs χ hχ hb hu hp y)) z :=
  ⟨actual_exitDuration_contDiffAt K hK hs χ hχ hb hu hp hId _ z
      (originalInputPhase_position_contDiff K hK hs χ hχ hb hu hp).contDiffAt
      (originalInputPhase_velocity_contDiffAt K hK hs χ hχ hb hu hp z hz),
    actual_exitPoint_contDiffAt K hK hs χ hχ hb hu hp hId _ z
      (originalInputPhase_position_contDiff K hK hs χ hχ hb hu hp).contDiffAt
      (originalInputPhase_velocity_contDiffAt K hK hs χ hχ hb hu hp z hz)⟩

#print axioms safeTangential_of_mem
#print axioms original_normal_contDiff
#print axioms originalInputPhase_pair
#print axioms originalInputPhase_position_contDiff
#print axioms originalInputPhase_velocity_contDiffAt
#print axioms originalInputPhase_eq_chi_inverse
#print axioms original_chi_actual_collision_contDiffAt
end CannasHarness.Smooth.Ch05OriginalChiSmoothFamily
