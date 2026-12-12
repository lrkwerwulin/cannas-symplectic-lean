import CannasHarness.Chapter05OriginalChiSmoothFamily
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter Topology
open scoped ContDiff RealInnerProductSpace
namespace CannasHarness.Smooth.Ch05SmoothNativeMirrorReturn
open Ch05OriginalArcSmoothInverse Ch05OriginalChiOrientation Ch05OriginalChiCircle
open Ch05LocalBoundaryDefining Ch05OriginalChiAnnulus Ch05OriginalChiSmoothFamily
open Ch05CanonicalInwardNormal Ch05ActualAnnulusPhase Ch05ActualSpecularReturn
open Ch05ContinuousSpecularReturn Ch05InwardChordHomeomorph Ch05ReversibleFreeFlight
open Ch05ActualCollisionTimeSmooth Ch05NativePlaneReflection

/-- Actual smooth ambient original-parameter recovery on the FULL
frontier near the chosen point. The boundary arc is proved open via the
original quotient, not assumed to be an embedded smooth chart. -/
theorem exists_actual_frontier_parameter_recovery (K : Set ℂ) (χ : ℝ → ℂ)
    (hχ : ContDiff ℝ ∞ χ) (hu : ∀ a, ‖deriv χ a‖ = 1) (hb : range χ = frontier K)
    (hp : Function.Periodic χ 1) (hId : BookOneTurnIdentification χ) (a : ℝ) :
    ∃ W : Set ℂ, IsOpen W ∧ χ a ∈ W ∧ ∃ ψ : ℂ → ℝ,
      ContDiffOn ℝ ∞ ψ W ∧ ψ (χ a) = a ∧
      ∀ z, z ∈ W → z ∈ frontier K → χ (ψ z) = z := by
  obtain ⟨E, hE, ha, hat, _, hsm, hl⟩ := exists_original_arc_full_smooth_chart χ hχ hu a
  have ho := original_boundary_map_isOpen K χ hχ.continuous hb hp hId E.source E.open_source
  obtain ⟨O, hO, hpre⟩ := isOpen_induced_iff.mp ho
  let W := O ∩ (tangentProjection χ a) ⁻¹' E.target
  have hWa : χ a ∈ W := by
    refine ⟨?_, hat⟩
    have hm : originalBoundaryPoint K χ hb a ∈ (originalBoundaryPoint K χ hb) '' E.source := ⟨a, ha, rfl⟩
    rw [← hpre] at hm
    exact hm
  refine ⟨W, hO.inter (E.open_target.preimage (tangentProjection χ a).continuous), hWa,
    (fun z => E.symm (tangentProjection χ a z)), ?_, hl a ha, ?_⟩
  · exact (hsm.comp (tangentProjection χ a).contDiff.contDiffOn (fun _ h => h)).mono inter_subset_right
  · intro z hz hzb
    have hm : (⟨z, hzb⟩ : frontier K) ∈ (originalBoundaryPoint K χ hb) '' E.source := by
      rw [← hpre]; exact hz.1
    obtain ⟨s, hs, hzs⟩ := hm
    have he : χ s = z := congrArg Subtype.val hzs
    rw [← he]
    exact congrArg χ (hl s hs)

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The actual selected original tangent is smooth along any actual
smooth frontier-valued family. Its local original parameter is constructed,
not a hypothesis or a replacement tangent. -/
theorem actual_boundaryTangent_contDiffAt (K : Set ℂ) (hK : IsCompact K) (hs : StrictConvex ℝ K)
    (χ : ℝ → ℂ) (hχ : ContDiff ℝ ∞ χ) (hb : range χ = frontier K)
    (hu : ∀ a, ‖deriv χ a‖ = 1) (hp : Function.Periodic χ 1)
    (hId : BookOneTurnIdentification χ) (p : P → frontier K) (x : P)
    (hpos : ContDiffAt ℝ ∞ (fun y => (p y).1) x) :
    ContDiffAt ℝ ∞ (fun y => boundaryTangent K χ hb (p y)) x := by
  obtain ⟨a, ha⟩ : ∃ a, χ a = (p x).1 := by rw [← mem_range, hb]; exact (p x).2
  obtain ⟨W, hW, hWa, ψ, hψ, _, hrec⟩ :=
    exists_actual_frontier_parameter_recovery K χ hχ hu hb hp hId a
  have hxW : (p x).1 ∈ W := ha ▸ hWa
  have hψat : ContDiffAt ℝ ∞ ψ ((p x).1) := hψ.contDiffAt (hW.mem_nhds hxW)
  have hd : ContDiff ℝ ∞ (deriv χ) := (contDiff_infty_iff_deriv.mp hχ).2
  have hcomp : ContDiffAt ℝ ∞ (fun y => deriv χ (ψ (p y).1)) x :=
    hd.contDiffAt.comp x (hψat.comp x hpos)
  apply hcomp.congr_of_eventuallyEq
  have hstay : ∀ᶠ y in 𝓝 x, (p y).1 ∈ W := hpos.continuousAt (hW.mem_nhds hxW)
  filter_upwards [hstay] with y hy
  exact original_tangent_at_any_parameter K hK.isClosed hs χ hχ hb hu hp
    (interiorPoint K hK.isClosed hs χ hb hu) (interiorPoint_mem K hK.isClosed hs χ hb hu)
    (p y) (ψ (p y).1) (hrec _ hy (p y).2)

theorem tangentReflection_contDiffAt (t v : P → ℂ) (x : P)
    (ht : ContDiffAt ℝ ∞ t x) (hv : ContDiffAt ℝ ∞ v x) :
    ContDiffAt ℝ ∞ (fun y => tangentReflection (t y) (v y)) x :=
  ((contDiffAt_const.mul (hv.inner ℝ ht)).smul ht).sub hv

variable [CompleteSpace P]

/-- The ACTUAL physical reflected return, not a supplied smooth bounce,
is C-infinity along every true smooth incoming family. -/
theorem actual_return_contDiffAt (K : Set ℂ) (hK : IsCompact K) (hs : StrictConvex ℝ K)
    (χ : ℝ → ℂ) (hχ : ContDiff ℝ ∞ χ) (hb : range χ = frontier K)
    (hu : ∀ a, ‖deriv χ a‖ = 1) (hp : Function.Periodic χ 1)
    (hId : BookOneTurnIdentification χ) (s : P → InwardPhase K) (x : P)
    (hpos : ContDiffAt ℝ ∞ (fun y => (s y).1.1) x)
    (hvel : ContDiffAt ℝ ∞ (fun y => (s y).1.2) x) :
    ContDiffAt ℝ ∞ (fun y => (billiardReturnHomeomorph K hK hs χ hχ hb hu hp (s y)).1) x := by
  let q : P → frontier K := fun y => ⟨exitPoint K hK hs (s y), (exit_spec K hK hs (s y)).endpoint⟩
  have hq : ContDiffAt ℝ ∞ (fun y => (q y).1) x :=
    actual_exitPoint_contDiffAt K hK hs χ hχ hb hu hp hId s x hpos hvel
  have ht := actual_boundaryTangent_contDiffAt K hK hs χ hχ hb hu hp hId q x hq
  have hv := tangentReflection_contDiffAt (fun y => boundaryTangent K χ hb (q y))
    (fun y => (s y).1.2) x ht hvel
  have he : (fun y => (billiardReturnHomeomorph K hK hs χ hχ hb hu hp (s y)).1) =
      fun y => ((q y).1, tangentReflection (boundaryTangent K χ hb (q y)) (s y).1.2) := by
    funext y
    exact Prod.ext (billiardReturn_position K hK hs χ hχ hb hu (s y))
      (billiardReturn_velocity K hK hs χ hχ hb hu (s y))
  rw [he]
  exact hq.prodMk hv

/-- Native inverse return: first mirror at the CURRENT base point,
then the genuine backwards first collision. Smoothness of the inverse
is independently proved from that construction, not inferred from a
mere topological inverse of a smooth map. -/
theorem actual_inverse_return_contDiffAt (K : Set ℂ) (hK : IsCompact K) (hs : StrictConvex ℝ K)
    (χ : ℝ → ℂ) (hχ : ContDiff ℝ ∞ χ) (hb : range χ = frontier K)
    (hu : ∀ a, ‖deriv χ a‖ = 1) (hp : Function.Periodic χ 1)
    (hId : BookOneTurnIdentification χ) (s : P → InwardPhase K) (x : P)
    (hpos : ContDiffAt ℝ ∞ (fun y => (s y).1.1) x)
    (hvel : ContDiffAt ℝ ∞ (fun y => (s y).1.2) x) :
    ContDiffAt ℝ ∞ (fun y => ((billiardReturnHomeomorph K hK hs χ hχ hb hu hp).symm (s y)).1) x := by
  let p : P → frontier K := fun y => ⟨(s y).1.1, (s y).2.1⟩
  have ht := actual_boundaryTangent_contDiffAt K hK hs χ hχ hb hu hp hId p x hpos
  have hv := tangentReflection_contDiffAt (fun y => boundaryTangent K χ hb (p y))
    (fun y => (s y).1.2) x ht hvel
  let u : P → OutwardPhase K := fun y =>
    (specularReflectionHomeomorph K hK hs χ hχ hb hu hp).symm (s y)
  let r : P → InwardPhase K := fun y => outwardFlipHomeomorph K (u y)
  have hrpos : ContDiffAt ℝ ∞ (fun y => (r y).1.1) x := hpos
  have hrvel : ContDiffAt ℝ ∞ (fun y => (r y).1.2) x := hv.neg
  have hq := actual_exitPoint_contDiffAt K hK hs χ hχ hb hu hp hId r x hrpos hrvel
  have he : (fun y => ((billiardReturnHomeomorph K hK hs χ hχ hb hu hp).symm (s y)).1) =
      fun y => (exitPoint K hK hs (r y), (u y).1.2) := by
    funext y
    exact freeFlight_inverse_value K hK hs (u y)
  rw [he]
  exact hq.prodMk hv

/-- In particular BOTH directions of the ACTUAL physical return are
smooth in the original literal open chi-arclength/tangential inputs. -/
theorem original_chi_both_physical_returns_smooth (K : Set ℂ) (hK : IsCompact K) (hs : StrictConvex ℝ K)
    (χ : ℝ → ℂ) (hχ : ContDiff ℝ ∞ χ) (hb : range χ = frontier K)
    (hu : ∀ a, ‖deriv χ a‖ = 1) (hp : Function.Periodic χ 1)
    (hId : BookOneTurnIdentification χ) (z : ℝ × ℝ) (hz : z.2 ∈ Ioo (-1 : ℝ) 1) :
    ContDiffAt ℝ ∞ (fun y => (billiardReturnHomeomorph K hK hs χ hχ hb hu hp
      (originalInputPhase K hK hs χ hχ hb hu hp y)).1) z ∧
    ContDiffAt ℝ ∞ (fun y => ((billiardReturnHomeomorph K hK hs χ hχ hb hu hp).symm
      (originalInputPhase K hK hs χ hχ hb hu hp y)).1) z := by
  have hpos := (originalInputPhase_position_contDiff K hK hs χ hχ hb hu hp).contDiffAt (x := z)
  have hvel := originalInputPhase_velocity_contDiffAt K hK hs χ hχ hb hu hp z hz
  exact ⟨actual_return_contDiffAt K hK hs χ hχ hb hu hp hId _ z hpos hvel,
    actual_inverse_return_contDiffAt K hK hs χ hχ hb hu hp hId _ z hpos hvel⟩

#print axioms exists_actual_frontier_parameter_recovery
#print axioms actual_boundaryTangent_contDiffAt
#print axioms tangentReflection_contDiffAt
#print axioms actual_return_contDiffAt
#print axioms actual_inverse_return_contDiffAt
#print axioms original_chi_both_physical_returns_smooth
end CannasHarness.Smooth.Ch05SmoothNativeMirrorReturn
