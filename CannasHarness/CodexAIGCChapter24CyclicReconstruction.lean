import CannasHarness.CodexAIGCChapter24ReducedCoordinates
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.InnerProductSpace.Basic

/-! Cannas da Silva §24.2, PDF156:b002–003,b006: retained Hamilton
equations and reconstruction in the actual reduced chart. -/

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped ContDiff Topology

namespace CannasHarness.Smooth.Ch24Coordinates
section Derivatives

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The linear inclusion of retained velocities into the full coordinates. -/
def retainVelocityInclusion : E × E →L[ℝ] FullCoordinates E :=
  ((ContinuousLinearMap.fst ℝ E E).prod (0 : E × E →L[ℝ] ℝ)).prod
    ((ContinuousLinearMap.snd ℝ E E).prod (0 : E × E →L[ℝ] ℝ))

/-- PDF156:b002: the derivative of the actual reduced Hamiltonian is the
retained part of the full derivative at any admissible lift. -/
theorem fderiv_reducedHamiltonianExtension
    {U : Set (FullCoordinates E)} {H : FullCoordinates E → ℝ}
    {r : E × E} {a c : ℝ} (hU : IsOpen U) (hH : ContDiffOn ℝ ∞ H U)
    (hI : IsIndependentOfCyclicPosition U H c)
    (ha : fill r a c ∈ U) :
    fderiv ℝ (reducedHamiltonianExtension U H c) r =
      (fderiv ℝ H (fill r a c)).comp retainVelocityInclusion := by
  let f : E × E → FullCoordinates E := fun s ↦ fill s a c
  have hfd : HasFDerivAt f retainVelocityInclusion r := by
    have hf : f = fun s : E × E ↦ retainVelocityInclusion s + fill (0, 0) a c := by
      funext s
      simp [f, fill, retainVelocityInclusion, Prod.add_def]
    rw [hf]
    exact (retainVelocityInclusion (E := E)).hasFDerivAt.add_const _
  have hV : IsOpen (f ⁻¹' U) := hU.preimage
    ((continuous_fst.prodMk continuous_const).prodMk
      (continuous_snd.prodMk continuous_const))
  have he : (H ∘ f) =ᶠ[𝓝 r] reducedHamiltonianExtension U H c := by
    filter_upwards [hV.mem_nhds (show r ∈ f ⁻¹' U from ha)] with s hs
    have hsr : s ∈ reducedPhaseSpace U c := ⟨a, hs⟩
    unfold reducedHamiltonianExtension
    rw [dif_pos hsr]
    exact (reducedHamiltonian_value hI ⟨s,hsr⟩ a hs).symm
  have hh := (hH.contDiffAt (hU.mem_nhds ha)).differentiableAt (by simp)
  exact ((hh.hasFDerivAt.comp r hfd).congr_of_eventuallyEq he.symm).fderiv

/-- Last momentum partial in the full chart, before reduction. -/
def cyclicMomentumSlope (H : FullCoordinates E → ℝ) (z : FullCoordinates E) : ℝ :=
  fderiv ℝ H z ((0,0),(0,1))

/-- Evaluate the transverse momentum partial at a chosen allowed point of
the cyclic-position fiber. For quadrature only, assume it is independent of
that lift. Fixed-level independence of H alone is not sufficient for this. -/
def reducedCyclicSlope (U : Set (FullCoordinates E)) (H : FullCoordinates E → ℝ)
    (c : ℝ) (r : E × E) : ℝ := by
  classical
  exact if hr : r ∈ reducedPhaseSpace U c then cyclicMomentumSlope H (fill r hr.choose c) else 0


/-- Being cyclic on the level also forces the last position partial to vanish. -/
theorem cyclicPositionPartial_zero
    {U : Set (FullCoordinates E)} {H : FullCoordinates E → ℝ}
    {r : E × E} {a c : ℝ} (hU : IsOpen U) (hH : ContDiffOn ℝ ∞ H U)
    (hI : IsIndependentOfCyclicPosition U H c) (ha : fill r a c ∈ U) :
    fderiv ℝ H (fill r a c) ((0,1),(0,0)) = 0 := by
  let f : ℝ → FullCoordinates E := fun s ↦ fill r s c
  have hf : HasDerivAt f ((0,1),(0,0)) a := by
    exact ((hasDerivAt_const a r.1).prodMk (hasDerivAt_id a)).prodMk
      ((hasDerivAt_const a r.2).prodMk (hasDerivAt_const a c))
  have hV : IsOpen (f ⁻¹' U) := hU.preimage
    ((continuous_const.prodMk continuous_id).prodMk
      (continuous_const.prodMk continuous_const))
  have he : (H ∘ f) =ᶠ[𝓝 a] fun _ ↦ H (fill r a c) := by
    filter_upwards [hV.mem_nhds (show a ∈ f ⁻¹' U from ha)] with s hs
    exact hI r s a hs ha
  have hh := (hH.contDiffAt (hU.mem_nhds ha)).differentiableAt (by simp)
  exact ((hh.hasFDerivAt.comp_hasDerivAt a hf).deriv.symm.trans
    ((hasDerivAt_const a (H (fill r a c))).congr_of_eventuallyEq he).deriv)

/-- Cyclic independence on nearby momentum levels, as in the source's
local cyclic chart, implies lift independence of the transverse partial. -/
theorem cyclicMomentumSlope_eq_of_nearby_cyclic
    {U : Set (FullCoordinates E)} {H : FullCoordinates E → ℝ}
    {r : E × E} {a b c : ℝ} (hU : IsOpen U) (hH : ContDiffOn ℝ ∞ H U)
    (hI : ∀ᶠ d in 𝓝 c, IsIndependentOfCyclicPosition U H d)
    (ha : fill r a c ∈ U) (hb : fill r b c ∈ U) :
    cyclicMomentumSlope H (fill r a c) = cyclicMomentumSlope H (fill r b c) := by
  let f := fun x d : ℝ ↦ fill r x d
  have hf (x : ℝ) : HasDerivAt (f x) ((0,0),(0,1)) c :=
    ((hasDerivAt_const c r.1).prodMk (hasDerivAt_const c x)).prodMk
      ((hasDerivAt_const c r.2).prodMk (hasDerivAt_id c))
  have hd (x : ℝ) (hx : f x c ∈ U) :
      HasDerivAt (H ∘ f x) (cyclicMomentumSlope H (f x c)) c :=
    ((hH.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt c (hf x)
  have hN (x : ℝ) (hx : f x c ∈ U) : ∀ᶠ d in 𝓝 c, f x d ∈ U :=
    (hf x).continuousAt.eventually_mem (hU.mem_nhds hx)
  have he : (H ∘ f a) =ᶠ[𝓝 c] (H ∘ f b) := by
    filter_upwards [hI,hN a ha,hN b hb] with d hda hdb hdc
    exact hda r a b hdb hdc
  exact ((hd a ha).congr_of_eventuallyEq he.symm).unique (hd b hb)

/-- On the actual reduced domain, choosing any allowed lift gives the same
transverse partial if that partial is cyclic-position independent. -/
theorem reducedCyclicSlope_value
    {U : Set (FullCoordinates E)} {H : FullCoordinates E → ℝ} {c a : ℝ} {r : E × E}
    (hSlope : ∀ (s : E × E) (x y : ℝ), fill s x c ∈ U → fill s y c ∈ U →
      cyclicMomentumSlope H (fill s x c) = cyclicMomentumSlope H (fill s y c))
    (ha : fill r a c ∈ U) :
    reducedCyclicSlope U H c r = cyclicMomentumSlope H (fill r a c) := by
  have hr : r ∈ reducedPhaseSpace U c := ⟨a,ha⟩
  unfold reducedCyclicSlope
  rw [dif_pos hr]
  exact hSlope r _ a hr.choose_spec ha

/-- The actual descended transverse partial is continuous on the reduced chart. -/
theorem reducedCyclicSlope_continuousAt
    {U : Set (FullCoordinates E)} {H : FullCoordinates E → ℝ} {c : ℝ} {r : E × E}
    (hU : IsOpen U) (hH : ContDiffOn ℝ ∞ H U)
    (hSlope : ∀ (s : E × E) (x y : ℝ), fill s x c ∈ U → fill s y c ∈ U →
      cyclicMomentumSlope H (fill s x c) = cyclicMomentumSlope H (fill s y c))
    (hr : r ∈ reducedPhaseSpace U c) :
    ContinuousAt (reducedCyclicSlope U H c) r := by
  obtain ⟨a,ha⟩ := hr
  let f := fun s : E × E ↦ fill s a c
  have hfc : Continuous f := (continuous_fst.prodMk continuous_const).prodMk
      (continuous_snd.prodMk continuous_const)
  have hd : ContinuousAt (cyclicMomentumSlope H) (f r) :=
    ((hH.contDiffAt (hU.mem_nhds ha)).continuousAt_fderiv (by simp)).clm_apply continuousAt_const
  apply (hd.comp hfc.continuousAt).congr
  filter_upwards [(hU.preimage hfc).mem_nhds (show r ∈ f ⁻¹' U from ha)] with s hs
  exact (reducedCyclicSlope_value hSlope hs).symm

end Derivatives

section Trajectories

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Full chart Hamilton equations at one instant along a path. The inner
products express the equations in any orthonormal Euclidean coordinate basis. -/
def IsFullHamiltonStep (H : FullCoordinates E → ℝ) (z dz : FullCoordinates E) : Prop :=
  (∀ v : E, inner ℝ dz.1.1 v = fderiv ℝ H z ((0,0),(v,0)) ∧
    inner ℝ dz.2.1 v = -fderiv ℝ H z ((v,0),(0,0))) ∧
  dz.1.2 = cyclicMomentumSlope H z ∧
  dz.2.2 = -fderiv ℝ H z ((0,1),(0,0))

/-- The two retained equations with the actual reduced Hamiltonian. -/
def IsReducedHamiltonStep (U : Set (FullCoordinates E)) (H : FullCoordinates E → ℝ)
    (c : ℝ) (r dr : E × E) : Prop :=
  ∀ v : E,
    inner ℝ dr.1 v = fderiv ℝ (reducedHamiltonianExtension U H c) r (0,v) ∧
    inner ℝ dr.2 v = -fderiv ℝ (reducedHamiltonianExtension U H c) r (v,0)

/-- The retained equations match the original ones exactly, and the only
remaining nontrivial equation is the cyclic-position velocity. -/
theorem fullHamiltonStep_fill_iff
    {U : Set (FullCoordinates E)} {H : FullCoordinates E → ℝ}
    {r dr : E × E} {a c da : ℝ} (hU : IsOpen U) (hH : ContDiffOn ℝ ∞ H U)
    (hI : IsIndependentOfCyclicPosition U H c) (ha : fill r a c ∈ U) :
    IsFullHamiltonStep H (fill r a c) (fill dr da 0) ↔
      IsReducedHamiltonStep U H c r dr ∧ da = cyclicMomentumSlope H (fill r a c) := by
  unfold IsFullHamiltonStep IsReducedHamiltonStep
  rw [fderiv_reducedHamiltonianExtension hU hH hI ha, cyclicPositionPartial_zero hU hH hI ha]
  simp [fill, retainVelocityInclusion]

/-- PDF156:b006. Reconstruct the full curve by the genuine quadrature,
on any time interval where the reconstructed lift remains in the chart.
The local integration hypotheses concern the actual reduced slope, not
an independently supplied trajectory or velocity. -/
theorem cyclicQuadrature_reconstructs
    {U : Set (FullCoordinates E)} {H : FullCoordinates E → ℝ} {c : ℝ}
    (hU : IsOpen U) (hH : ContDiffOn ℝ ∞ H U) (hI : IsIndependentOfCyclicPosition U H c)
    (hSlope : ∀ (s : E × E) (x y : ℝ), fill s x c ∈ U → fill s y c ∈ U →
      cyclicMomentumSlope H (fill s x c) = cyclicMomentumSlope H (fill s y c))
    (r dr : ℝ → E × E) (a₀ : ℝ) (J : Set ℝ)
    (hr : ∀ t ∈ J, HasDerivAt r (dr t) t ∧ IsReducedHamiltonStep U H c (r t) (dr t))
    (hInt : ∀ t ∈ J, IntervalIntegrable (fun u ↦ reducedCyclicSlope U H c (r u))
      MeasureTheory.volume 0 t)
    (hMeas : ∀ t ∈ J, StronglyMeasurableAtFilter
      (fun u ↦ reducedCyclicSlope U H c (r u)) (𝓝 t))
    (hCont : ∀ t ∈ J, ContinuousAt (fun u ↦ reducedCyclicSlope U H c (r u)) t)
    (hChart : ∀ t ∈ J, fill (r t)
      (a₀ + ∫ u in (0 : ℝ)..t, reducedCyclicSlope U H c (r u)) c ∈ U) :
    let a := fun t : ℝ ↦ a₀ + ∫ u in (0 : ℝ)..t, reducedCyclicSlope U H c (r u)
    let γ := fun t ↦ fill (r t) (a t) c
    a 0 = a₀ ∧ ∀ t ∈ J, ∃ dz, HasDerivAt γ dz t ∧ IsFullHamiltonStep H (γ t) dz := by
  dsimp only
  refine ⟨by simp, ?_⟩
  intro t ht
  let a := fun s : ℝ ↦ a₀ + ∫ u in (0 : ℝ)..s, reducedCyclicSlope U H c (r u)
  let da := reducedCyclicSlope U H c (r t)
  have ha : HasDerivAt a da t :=
    (intervalIntegral.integral_hasDerivAt_right (hInt t ht) (hMeas t ht) (hCont t ht)).const_add a₀
  refine ⟨fill (dr t) da 0, ?_, ?_⟩
  · have hp := (hr t ht).1
    exact (hp.fst.prodMk ha).prodMk (hp.snd.prodMk (hasDerivAt_const t c))
  · exact (fullHamiltonStep_fill_iff hU hH hI (hChart t ht)).2
      ⟨(hr t ht).2, reducedCyclicSlope_value hSlope (hChart t ht)⟩

/-- The chart-local form of reconstruction: smoothness on the actual
chart supplies the integrability and continuity used by the quadrature. -/
theorem cyclicQuadrature_reconstructs_on_open_interval
    {U : Set (FullCoordinates E)} {H : FullCoordinates E → ℝ} {c : ℝ}
    (hU : IsOpen U) (hH : ContDiffOn ℝ ∞ H U)
    (hI : ∀ᶠ d in 𝓝 c, IsIndependentOfCyclicPosition U H d)
    (r dr : ℝ → E × E) (a₀ : ℝ) (J : Set ℝ)
    (hJ : IsOpen J) (hInterval : ∀ t ∈ J, uIcc 0 t ⊆ J)
    (hr : ∀ t ∈ J, HasDerivAt r (dr t) t ∧ IsReducedHamiltonStep U H c (r t) (dr t))
    (hChart : ∀ t ∈ J, fill (r t)
      (a₀ + ∫ u in (0 : ℝ)..t, reducedCyclicSlope U H c (r u)) c ∈ U) :
    let a := fun t : ℝ ↦ a₀ + ∫ u in (0 : ℝ)..t, reducedCyclicSlope U H c (r u)
    let γ := fun t ↦ fill (r t) (a t) c
    a 0 = a₀ ∧ ∀ t ∈ J, ∃ dz, HasDerivAt γ dz t ∧ IsFullHamiltonStep H (γ t) dz := by
  have hSlope (s : E × E) (x y : ℝ) (hx : fill s x c ∈ U) (hy : fill s y c ∈ U) :=
    cyclicMomentumSlope_eq_of_nearby_cyclic hU hH hI hx hy
  have hCont (t : ℝ) (ht : t ∈ J) :
      ContinuousAt (fun u ↦ reducedCyclicSlope U H c (r u)) t := by
    have hred := reducedCyclicSlope_continuousAt hU hH hSlope ⟨_,hChart t ht⟩
    exact hred.comp (hr t ht).1.continuousAt
  have hco : ContinuousOn (fun u ↦ reducedCyclicSlope U H c (r u)) J :=
    fun t ht ↦ (hCont t ht).continuousWithinAt
  apply cyclicQuadrature_reconstructs hU hH (mem_of_mem_nhds hI) hSlope r dr a₀ J hr
    (fun t ht ↦ (hco.mono (hInterval t ht)).intervalIntegrable)
    (fun t ht ↦ ContinuousOn.stronglyMeasurableAtFilter hJ hco t ht) hCont hChart

end Trajectories

#print axioms fderiv_reducedHamiltonianExtension
#print axioms cyclicPositionPartial_zero
#print axioms cyclicMomentumSlope_eq_of_nearby_cyclic
#print axioms fullHamiltonStep_fill_iff
#print axioms cyclicQuadrature_reconstructs
#print axioms cyclicQuadrature_reconstructs_on_open_interval

end CannasHarness.Smooth.Ch24Coordinates
