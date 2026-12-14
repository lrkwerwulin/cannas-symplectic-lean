import CannasHarness.Chapter30ActualRadianMarkedZeroJetTranslation
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Analysis.Calculus.MeanValue

/-! Genuine analytic implication for the original arbitrary finite
radian torus: freeness of the actual point forces injectivity of the
native marked orbit jet. The proof uses true chart mean value. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1100000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

noncomputable section
namespace Cannas.ActualBookNearbyFree
open Set Function Filter Topology TopologicalSpace
open scoped ContDiff Manifold

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)

/-- Work in a bona-fide native chart around γ(t). All points of
the sufficiently small real ball stay in that SAME chart. -/
theorem book_native_zero_real_curve_jet_locally_constant
    (γ : ℝ → M) (hγ : Continuous γ)
    (hJet : ∀ s, HasMFDerivAt IR IE γ s 0) (t : ℝ) :
    ∃ r > 0, ∀ s ∈ Metric.ball t r, γ s = γ t := by
  let χ := chartAt E (γ t)
  let S : Set ℝ := γ ⁻¹' χ.source
  have hS : IsOpen S := χ.open_source.preimage hγ
  have ht : t ∈ S := mem_chart_source E (γ t)
  obtain ⟨r,hr,hrS⟩ := Metric.mem_nhds_iff.mp (hS.mem_nhds ht)
  let F : ℝ → E := χ ∘ γ
  have hF (s : ℝ) (hs : s∈Metric.ball t r) : HasFDerivAt F (0 : ℝ →L[ℝ] E) s := by
    have hχ : ContMDiffAt IE IE ∞ χ (γ s) :=
      (contMDiffOn_chart (I:=IE) (n:=∞) (x:=γ t)).contMDiffAt
        (χ.open_source.mem_nhds (hrS hs))
    have hD := ((hχ.mdifferentiableAt (by simp)).hasMFDerivAt).comp s (hJet s)
    exact (hD.congr_mfderiv (ContinuousLinearMap.comp_zero _)).hasFDerivAt
  have hDiff : DifferentiableOn ℝ F (Metric.ball t r) :=
    fun s hs => (hF s hs).differentiableAt.differentiableWithinAt
  have hz (s : ℝ) (hs : s∈Metric.ball t r) : fderivWithin ℝ F (Metric.ball t r) s = 0 :=
    (hF s hs).hasFDerivWithinAt.fderivWithin (Metric.isOpen_ball.uniqueDiffWithinAt hs)
  refine ⟨r,hr,fun s hs => ?_⟩
  have he := (convex_ball t r).is_const_of_fderivWithin_eq_zero hDiff hz hs (Metric.mem_ball_self hr)
  exact χ.injOn (hrS hs) ht he

variable [T2Space M]

/-- Convert local constancy along the genuine line to global
constancy, using connectedness of R and the actual Hausdorff target. -/
theorem book_native_zero_real_curve_jet_const
    (γ : ℝ → M) (hγ : Continuous γ)
    (hJet : ∀ s, HasMFDerivAt IR IE γ s 0) (t : ℝ) : γ t = γ 0 := by
  let S : Set ℝ := {s | γ s = γ 0}
  have ho : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro v hv
    obtain ⟨r,hr,hv'⟩ := book_native_zero_real_curve_jet_locally_constant γ hγ hJet v
    exact Filter.mem_of_superset (Metric.ball_mem_nhds v hr) (fun s hs => (hv' s hs).trans hv)
  have hc : IsClosed S := isClosed_eq hγ continuous_const
  have he : S = univ := IsClopen.eq_univ ⟨hc,ho⟩ ⟨0,rfl⟩
  have ht : t ∈ S := he.symm ▸ mem_univ t
  exact ht

variable {ι : Type*} [Fintype ι] [MulAction (BookRadianTorus ι) M]
local notation "Y" => (ι → ℝ)
local notation "IY" => 𝓘(ℝ,ι→ℝ)
local notation "IAct" => (ModelWithCorners.prod IY IE)

/-- Freeness uses literal original group points; the injection is
the actual native derivative of the original real-clock orbit map. -/
theorem book_actual_radian_free_point_orbit_jet_injective
    (hAct : ContMDiff IAct IE ∞ (bookRadianRealClockAction (ι:=ι) (M:=M)))
    (x : M) (hFree : ∀ g : BookRadianTorus ι, g • x = x → g = 1) :
    Injective (bookRadianMarkedAmbientOrbitJet (ι:=ι) (E:=E) x : Y →L[ℝ] E) := by
  intro u v huv
  let a := u-v
  have hz : bookRadianMarkedAmbientOrbitJet (ι:=ι) (E:=E) x a = 0 := by
    change bookRadianMarkedAmbientOrbitJet (ι:=ι) (E:=E) x (u-v) = 0
    rw [map_sub,huv,sub_self]
  let γ := bookRadianMarkedOrbitLine (ι:=ι) x a
  have hγ : ContMDiff IR IE ∞ γ := book_radian_marked_orbit_line_smooth (ι:=ι) (E:=E) hAct x a
  have hJ (t : ℝ) : HasMFDerivAt IR IE γ t 0 :=
    book_radian_marked_orbit_line_zero_jet_all (ι:=ι) (E:=E) hAct x a hz t
  have hFix (t : ℝ) : bookRadianMarkedPhase (t•a) • x = x :=
    (book_native_zero_real_curve_jet_const γ hγ.continuous hJ t).trans
      (book_radian_marked_orbit_line_zero x a)
  have hP : a = 0 := book_radian_marked_phase_detect_line a (fun t => hFree _ (hFix t))
  exact sub_eq_zero.mp hP

end Cannas.ActualBookNearbyFree
