import CannasHarness.Chapter29LiteralBookSphereNativeLatitude
import CannasHarness.Chapter29LiteralBookSphereNativeHeightHamilton

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1400000
noncomputable section

open Set Function Topology Complex
open scoped ContDiff Manifold
namespace CannasHarness.Chapter29LiteralBookSphereNativeHeightStrata
open CannasHarness.Chapter29LiteralBookCylinderSphere
open CannasHarness.Chapter29LiteralBookAuthorLevelSphere
open CannasHarness.Chapter29LiteralBookIntervalSphereComparison
open CannasHarness.Chapter29LiteralBookRoundSphereOppositeCharts
open CannasHarness.Chapter29LiteralBookRoundSphereNativeAtlas
open CannasHarness.Chapter29LiteralBookSphereOutwardArea
open CannasHarness.Chapter29LiteralBookRoundSphereNativeArea
open CannasHarness.Chapter29LiteralBookSphereRoundAreaComparison
open CannasHarness.Chapter29LiteralBookSpherePeriodRotation
open CannasHarness.Chapter29LiteralBookSphereNativeRotationJet
open CannasHarness.Chapter29LiteralBookSpherePhysicalHeightJets
open CannasHarness.Chapter29LiteralBookSphereNativeHeightHamilton
open CannasHarness.Chapter29LiteralBookSpherePhaseClock
open CannasHarness.Chapter29LiteralBookSphereNativePhase
open CannasHarness.Chapter29LiteralBookSpherePhysicalLatitude

local notation "I₁" => 𝓘(ℝ,ℝ)
local notation "I₂" => 𝓘(ℝ,ℂ)
local notation "I₁₂" => ModelWithCorners.prod I₁ I₂
local notation "I₃" => 𝓘(ℝ,BookCartesian3)
local instance : ChartedSpace ℂ BookRoundSphere := bookRoundSphereChartedSpace
local instance : IsManifold I₂ ∞ BookRoundSphere := bookRoundSphere_real_isManifold
local instance : ChartedSpace ℝ BookUnitPhase := bookNativeUnitPhaseChartedSpace
local instance : IsManifold I₁ ∞ BookUnitPhase := bookNativeUnitPhase_isManifold

/-- The actual residual phase itself, not a non-periodic real parameter. -/
def bookSphereUnitPhaseRotate (u : BookUnitPhase) (p : BookRoundSphere) : BookRoundSphere :=
  bookSpherePoint (u.val * bookSphereHorizontal p) (bookSphereHeight p) (by
    rw [Complex.normSq_mul,bookPhase_normSq,one_mul]
    exact bookSphere_coordinates_energy p)

theorem bookSphereUnitPhaseRotate_clock (t : ℝ) (p : BookRoundSphere) :
    bookSphereUnitPhaseRotate (bookSpherePeriodPhase t) p = bookSphereRealRotation t p := rfl

def bookGeometricPhaseProduct (u v : BookUnitPhase) : BookUnitPhase :=
  bookPhasePoint (u.val*v.val) (by rw [norm_mul,bookPhase_norm u,bookPhase_norm v,one_mul])

theorem bookSphereUnitPhaseRotate_identity (p : BookRoundSphere) :
    bookSphereUnitPhaseRotate bookLatitudeBasePhase p = p := by
  apply bookSpherePoint_eq_of_coordinates
  · rw [bookSphereUnitPhaseRotate,bookSpherePoint_horizontal]
    change (1 : ℂ)*bookSphereHorizontal p = _
    exact one_mul _
  · rfl

theorem bookSphereUnitPhaseRotate_multiplicative (u v : BookUnitPhase) (p : BookRoundSphere) :
    bookSphereUnitPhaseRotate (bookGeometricPhaseProduct u v) p =
      bookSphereUnitPhaseRotate u (bookSphereUnitPhaseRotate v p) := by
  apply bookSpherePoint_eq_of_coordinates
  · simp only [bookSphereUnitPhaseRotate,bookSpherePoint_horizontal]
    exact mul_assoc _ _ _
  · rfl

/-- Direct literal comparison with the book ambient residual phase (1,u). -/
theorem bookSphereUnitPhaseRotate_original (u : BookUnitPhase) (w : BookAuthorIntervalLevel) :
    bookAuthorDiagonalSphereHomeomorph
      (bookAuthorOrbitProjection (bookAuthorResidualRotation u w)) =
      bookSphereUnitPhaseRotate u (bookAuthorDiagonalSphereHomeomorph (bookAuthorOrbitProjection w)) := by
  obtain ⟨t, rfl⟩ := phaseClock_surjective u
  exact bookSphereRealRotation_original_w t w

def bookSphereOriginalUnitPhasePair (x : BookUnitPhase × BookRoundSphere) : BookRoundSphere :=
  bookSphereUnitPhaseRotate x.1 x.2

/-- Genuinely jointly smooth actual phase action in the constructed
clock atlas, including at the two poles of the same sphere. -/
theorem bookSphereOriginalUnitPhase_joint_smooth :
    ContMDiff I₁₂ I₂ ∞ bookSphereOriginalUnitPhasePair := by
  intro x
  obtain ⟨k,hk⟩ : ∃ k, x.1 ∈ (bookPhaseClockChart k).source := by
    rcases bookPhaseClockChart_cover x.1 with h|h
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  let U : Set (BookUnitPhase × BookRoundSphere) := Prod.fst ⁻¹' (bookPhaseClockChart k).source
  have hx : x ∈ U := hk
  have hU : IsOpen U := (bookPhaseClockChart k).open_source.preimage continuous_fst
  have hread : ContMDiffOn I₁₂ I₁ ∞ (fun y : BookUnitPhase × BookRoundSphere =>
      bookPhaseClockChart k y.1) U :=
    (contMDiffOn_of_mem_maximalAtlas
      (IsManifold.subset_maximalAtlas (bookPhaseClockChart_mem_atlas k))).comp
        contMDiff_fst.contMDiffOn (fun _ hu => hu)
  have hadd : ContMDiff I₁ I₁ ∞ (fun t : ℝ => t + phaseChartShift k) :=
    (contDiff_id.add contDiff_const).contMDiff
  have hpair : ContMDiffOn I₁₂ I₁₂ ∞ (fun y : BookUnitPhase × BookRoundSphere =>
      (bookPhaseClockChart k y.1 + phaseChartShift k,y.2)) U :=
    (hadd.comp_contMDiffOn hread).prodMk contMDiff_snd.contMDiffOn
  have hw := bookSphereRealRotation_joint_smooth.comp_contMDiffOn hpair
  apply (hw.congr ?_).contMDiffAt (hU.mem_nhds hx)
  intro y hy
  have e : bookSpherePeriodPhase (bookPhaseClockChart k y.1 + phaseChartShift k) = y.1 := by
    apply Subtype.ext
    change P (bookPhaseClockChart k y.1 + phaseChartShift k) = y.1.val
    rw [← phaseChartParameter_coe]
    exact congrArg Subtype.val ((bookPhaseClockChart k).left_inv hy)
  change bookSphereOriginalUnitPhasePair y =
    bookSphereRealRotation (bookPhaseClockChart k y.1 + phaseChartShift k) y.2
  rw [← bookSphereUnitPhaseRotate_clock,e]
  rfl

theorem bookSphereUnitPhaseRotate_free_of_interior (u v : BookUnitPhase) (p : BookRoundSphere)
    (hp : bookSphereHeight p ∈ Ioo (-1 : ℝ) 1) :
    bookSphereUnitPhaseRotate u p = bookSphereUnitPhaseRotate v p ↔ u = v := by
  constructor
  · intro he
    have h := congrArg bookSphereHorizontal he
    simp only [bookSphereUnitPhaseRotate,bookSpherePoint_horizontal] at h
    exact Subtype.ext (mul_right_cancel₀ ((bookSphere_horizontal_ne_iff_open p).mpr hp) h)
  · rintro rfl
    rfl

/-- Any two actual points in the same regular latitude have exactly
one residual geometric phase taking the first to the second. -/
theorem bookPhysicalLatitude_unique_phase {h : ℝ} (hh : h ∈ Ioo (-1 : ℝ) 1)
    (p q : BookPhysicalLatitude h) :
    ∃! u : BookUnitPhase, bookSphereUnitPhaseRotate u p.val = q.val := by
  let p0 := (bookPhysicalLatitudeHomeomorph hh bookLatitudeBasePhase).val
  have hP : p.val ∈ bookSphereHeight ⁻¹' ({h} : Set ℝ) := p.property
  have hQ : q.val ∈ bookSphereHeight ⁻¹' ({h} : Set ℝ) := q.property
  rw [bookPhysicalLatitude_eq_clockOrbit h hh] at hP hQ
  obtain ⟨t,ht⟩ := hP
  obtain ⟨s,hs⟩ := hQ
  change bookSphereRealRotation t p0 = p.val at ht
  change bookSphereRealRotation s p0 = q.val at hs
  let u := bookSpherePeriodPhase (s-t)
  have hu : bookSphereUnitPhaseRotate u p.val = q.val := by
    change bookSphereUnitPhaseRotate (bookSpherePeriodPhase (s-t)) p.val = q.val
    rw [bookSphereUnitPhaseRotate_clock,← ht,← bookSphereRealRotation_add,sub_add_cancel,hs]
  refine ⟨u,hu,?_⟩
  intro v hv
  exact (bookSphereUnitPhaseRotate_free_of_interior v u p.val
    ((p.property.symm ▸ hh) : bookSphereHeight p.val ∈ Ioo (-1 : ℝ) 1)).mp (hv.trans hu.symm)

theorem bookSpherePeriodGenerator_ne_of_interior (p : BookRoundSphere)
    (hp : bookSphereHeight p ∈ Ioo (-1 : ℝ) 1) : bookSpherePeriodGenerator p ≠ 0 := by
  intro h
  have e := bookSphereNativeGenerator_cartesian p
  rw [h,map_zero] at e
  have hx := congrArg (fun v : BookCartesian3 => v 1) e.symm
  have hy := congrArg (fun v : BookCartesian3 => v 0) e.symm
  change (2*Real.pi)*(bookSphereHorizontal p).re = 0 at hx
  change -(2*Real.pi)*(bookSphereHorizontal p).im = 0 at hy
  have hz : bookSphereHorizontal p = 0 := by
    apply Complex.ext
    · exact (mul_eq_zero.mp hx).resolve_left Real.two_pi_pos.ne'
    · exact (mul_eq_zero.mp hy).resolve_left (neg_ne_zero.mpr Real.two_pi_pos.ne')
  exact (bookSphere_horizontal_ne_iff_open p).mpr hp hz

/-- Every actual interior latitude is regular in the unchanged
native atlas, and every non-interior one is critical. -/
theorem bookPhysicalHeight_regular_iff_interior (p : BookRoundSphere) :
    Surjective (mfderiv I₂ I₁ bookSphereHeight p) ↔
      bookSphereHeight p ∈ Ioo (-1 : ℝ) 1 := by
  let L : ℂ →L[ℝ] ℝ := mfderiv I₂ I₁ bookSphereHeight p
  change Surjective L ↔ _
  constructor
  · intro h
    by_contra hn
    have hz : bookSphereHorizontal p = 0 := by
      by_contra hne
      exact hn ((bookSphere_horizontal_ne_iff_open p).mp hne)
    obtain ⟨v,hv⟩ := h (1 : ℝ)
    have hv0 : L v = (0 : ℝ) := bookSpherePhysicalHeight_critical_axis p hz v
    exact zero_ne_one (hv0.symm.trans hv)
  · intro hp
    have hL : ∃ v : ℂ, L v ≠ 0 := by
      by_contra! hn
      have hZ := bookSphereNativeAuthorArea_nondegenerate p (bookSpherePeriodGenerator p)
        (fun v => (bookSphereNativeHeight_hamiltonian p v).trans (hn v))
      exact bookSpherePeriodGenerator_ne_of_interior p hp hZ
    obtain ⟨v,hv⟩ := hL
    intro b
    refine ⟨(b / L v) • v,?_⟩
    calc
      L ((b / L v) • v) = (b / L v) * L v := L.map_smul _ _
      _ = b := div_mul_cancel₀ b hv

theorem bookPhysicalHeight_critical_iff_poles (p : BookRoundSphere) :
    (¬ Surjective (mfderiv I₂ I₁ bookSphereHeight p)) ↔
       p = bookNorthSpherePole ∨ p = bookSouthSpherePole := by
  rw [bookPhysicalHeight_regular_iff_interior,← bookSphere_height_eq_northPole,
      ← bookSphere_height_eq_southPole]
  have H := bookSphereHeight_mem p
  change ¬ (-1 < bookSphereHeight p ∧ bookSphereHeight p < 1) ↔ _
  constructor
  · intro h
    by_cases hn : bookSphereHeight p = 1
    · exact Or.inl hn
    · right
      by_contra hs
      exact h ⟨lt_of_le_of_ne H.1 (Ne.symm hs),lt_of_le_of_ne H.2 hn⟩
  · rintro (h|h) ⟨a,b⟩
    · linarith
    · linarith

theorem bookPhysicalHeight_endpoint_fibers :
    bookSphereHeight ⁻¹' ({1} : Set ℝ) = {bookNorthSpherePole} ∧
      bookSphereHeight ⁻¹' ({-1} : Set ℝ) = {bookSouthSpherePole} := by
  constructor
  · ext p
    exact bookSphere_height_eq_northPole p
  · ext p
    exact bookSphere_height_eq_southPole p

#print axioms bookSphereUnitPhaseRotate_identity
#print axioms bookSphereUnitPhaseRotate_multiplicative
#print axioms bookSphereUnitPhaseRotate_original
#print axioms bookSphereOriginalUnitPhase_joint_smooth
#print axioms bookSphereUnitPhaseRotate_free_of_interior
#print axioms bookPhysicalLatitude_unique_phase
#print axioms bookSpherePeriodGenerator_ne_of_interior
#print axioms bookPhysicalHeight_regular_iff_interior
#print axioms bookPhysicalHeight_critical_iff_poles
#print axioms bookPhysicalHeight_endpoint_fibers
end CannasHarness.Chapter29LiteralBookSphereNativeHeightStrata

