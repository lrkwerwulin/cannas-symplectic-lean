import CannasHarness.CodexAIGCChapter25NativeHopfPhase

/-! True local product trivializations for the Hopf projection, in the
actual affine open cover. Both sides are smooth in the verified affine
coordinates; the bundles have the literal original circle action. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
noncomputable section

open Set Metric Topology TopologicalSpace
open scoped Manifold ContDiff
open CannasHarness.Smooth.Ch11Sphere

namespace CannasHarness.Smooth.Ch25Hopf

attribute [local instance] hopfProjectiveTopology

variable (n : ℕ)
local notation "S" => ReebUnitSphere n
local notation "A" => ReebSphereAmbient n
local notation "Iₛ" => 𝓡 (2*n+1)
local notation "Iₜ" => ModelWithCorners.prod 𝓘(ℝ,HopfAffine n) (𝓡 1)
local instance dimSphereHopfTriv : Fact (Module.finrank ℝ A = (2*n+1)+1) := ⟨by simp⟩

def hopfChartForward (i : Fin (n+1)) (p : hopfTotalOpen n i) : HopfAffine n × Circle :=
  (hopfAffineRatios n i (complexCoordinates n p.val.val),hopfPhase n i p)

def hopfChartInverse (i : Fin (n+1)) (z : HopfAffine n × Circle) : hopfTotalOpen n i :=
  hopfScaleOnOpen n i z.2 (hopfSectionOnOpen n i z.1)

theorem hopfChartForward_contMDiff (i : Fin (n+1)) :
    ContMDiff Iₛ Iₜ ∞ (hopfChartForward n i) :=
  (hopfRatio_contMDiff n i).prodMk (hopfPhase_contMDiff n i)

theorem hopfChartInverse_contMDiff (i : Fin (n+1)) :
    ContMDiff Iₜ Iₛ ∞ (hopfChartInverse n i) := by
  apply (ContMDiff.subtypeVal_comp_iff (I := Iₜ) (I' := Iₛ) (hopfTotalOpen n i) _).1
  exact (hopfCircleScale_contMDiff n).comp
    (contMDiff_snd.prodMk ((hopfAffineSection_contMDiff n i).comp contMDiff_fst))

theorem hopfChartInverse_projects (i : Fin (n+1)) (z : HopfAffine n × Circle) :
    hopfProjectivization n (hopfChartInverse n i z).val = hopfFromAffine n i z.1 := by
  change hopfProjectivization n (hopfCircleScale n z.2 (hopfAffineSection n i z.1)) = _
  rw [hopfCircleScale_projects,hopfAffineSection_projects]

theorem hopfChartLeftInverse (i : Fin (n+1)) :
    Function.LeftInverse (hopfChartInverse n i) (hopfChartForward n i) := by
  intro p
  let z := (hopfChartForward n i p).1
  let s := hopfSectionOnOpen n i z
  have hproj : hopfProjectivization n s.val = hopfProjectivization n p.val := by
    change hopfProjectivization n (hopfAffineSection n i z) = _
    rw [hopfAffineSection_projects]
    have hz : z = hopfAffineCoordinates n i (hopfProjectivization n p.val) := rfl
    rw [hz]
    exact hopfFromAffine_affineCoordinates n i _ ((hopfAffineDomain_proj n i p.val).2 p.property)
  obtain ⟨g,hg⟩ := (hopfProjection_eq_iff_circleOrbit n s.val p.val).1 hproj
  have h : hopfScaleOnOpen n i g s = p := Subtype.ext hg
  have hphase : hopfPhase n i p = g := by
    rw [← h,hopfPhase_scale]
    change g * hopfPhase n i (hopfSectionOnOpen n i z) = g
    rw [hopfPhase_section,mul_one]
  change hopfScaleOnOpen n i (hopfPhase n i p) s = p
  rwa [hphase]

theorem hopfChartRightInverse (i : Fin (n+1)) :
    Function.RightInverse (hopfChartInverse n i) (hopfChartForward n i) := by
  intro z
  apply Prod.ext
  · change hopfAffineCoordinates n i
      (hopfProjectivization n (hopfChartInverse n i z).val) = z.1
    rw [hopfChartInverse_projects,hopfAffineCoordinates_fromAffine]
  · change hopfPhase n i (hopfScaleOnOpen n i z.2 (hopfSectionOnOpen n i z.1)) = z.2
    rw [hopfPhase_scale,hopfPhase_section,mul_one]

/-- Actual affine-coordinate trivialization with verified smooth inverse. -/
def hopfSmoothChart (i : Fin (n+1)) : hopfTotalOpen n i ≃ₜ HopfAffine n × Circle where
  toFun := hopfChartForward n i
  invFun := hopfChartInverse n i
  left_inv := hopfChartLeftInverse n i
  right_inv := hopfChartRightInverse n i
  continuous_toFun := (hopfChartForward_contMDiff n i).continuous
  continuous_invFun := (hopfChartInverse_contMDiff n i).continuous

/-- Genuine local trivialization over the original projective base. -/
def hopfLocalTrivialization (i : Fin (n+1)) :
    hopfTotalOpen n i ≃ₜ hopfAffineDomain n i × Circle :=
  (hopfSmoothChart n i).trans ((hopfAffineChart n i).symm.prodCongr (Homeomorph.refl Circle))

theorem hopfLocalTrivialization_projects (i : Fin (n+1)) (p : hopfTotalOpen n i) :
    ((hopfLocalTrivialization n i p).1 : HopfProjective n) = hopfProjectivization n p.val := by
  change hopfFromAffine n i (hopfAffineCoordinates n i (hopfProjectivization n p.val)) = _
  exact hopfFromAffine_affineCoordinates n i _ ((hopfAffineDomain_proj n i p.val).2 p.property)

theorem hopfLocalTrivialization_action (i : Fin (n+1)) (g : Circle) (p : hopfTotalOpen n i) :
    hopfLocalTrivialization n i (hopfScaleOnOpen n i g p) =
      ((hopfLocalTrivialization n i p).1,g * (hopfLocalTrivialization n i p).2) := by
  apply Prod.ext
  · apply Subtype.ext
    rw [hopfLocalTrivialization_projects,hopfLocalTrivialization_projects]
    exact hopfCircleScale_projects n g p.val
  · exact hopfPhase_scale n i g p

/-- The actual circle acts freely, fibers are true orbits, the base
has the quotient topology, and the precise affine-open products
commute with projection and identify scalar action with left
multiplication. For n=1 this is the bundle of §25.1. -/
theorem hopf_principal_local_trivializations :
    IsQuotientMap (hopfProjectivization n) ∧
    (∀ p q : S, hopfProjectivization n p = hopfProjectivization n q ↔
      ∃ g : Circle, hopfCircleScale n g p = q) ∧
    (∀ (p : S) (g h : Circle), hopfCircleScale n g p = hopfCircleScale n h p → g = h) ∧
    ∀ q : HopfProjective n, ∃ i : Fin (n+1), q ∈ hopfAffineDomain n i ∧
      ∃ e : hopfTotalOpen n i ≃ₜ hopfAffineDomain n i × Circle,
        (∀ p : hopfTotalOpen n i, (e p).1.val = hopfProjectivization n p.val) ∧
        ∀ (g : Circle) (p : hopfTotalOpen n i), e (hopfScaleOnOpen n i g p) =
          ((e p).1,g * (e p).2) := by
  refine ⟨hopfProjection_isQuotientMap n,hopfProjection_eq_iff_circleOrbit n,
    (fun _ _ _ h ↦ hopfCircleScale_free n h),?_⟩
  intro q
  obtain ⟨i,hi⟩ := hopfAffineDomains_cover n q
  exact ⟨i,hi,hopfLocalTrivialization n i,hopfLocalTrivialization_projects n i,
    hopfLocalTrivialization_action n i⟩

end CannasHarness.Smooth.Ch25Hopf
