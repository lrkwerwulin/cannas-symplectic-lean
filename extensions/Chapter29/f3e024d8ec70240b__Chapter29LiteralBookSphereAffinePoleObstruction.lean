import CannasHarness.Chapter29LiteralBookWPhysicalCrossSupportSqrtJet
import CannasHarness.Chapter29LiteralBookSphereNativeHeightHamilton

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 900000
noncomputable section

open Set Function Topology ContinuousLinearMap
open scoped Manifold ContDiff
namespace CannasHarness.Chapter29LiteralBookSphereAffinePoleObstruction
open CannasHarness.Chapter29LiteralBookCylinderSphere
open CannasHarness.Chapter29LiteralBookAuthorLevelSphere
open CannasHarness.Chapter29LiteralBookIntervalSphereComparison
open CannasHarness.Chapter29LiteralBookRoundSphereOppositeCharts
open CannasHarness.Chapter29LiteralBookRoundSphereNativeAtlas
open CannasHarness.Chapter29LiteralBookSpherePhysicalHeightJets
open CannasHarness.Chapter29LiteralBookSphereNativeHeightHamilton
open CannasHarness.Chapter29LiteralBookWPhysicalCrossSupportWindow

local notation "I₁" => 𝓘(ℝ,ℝ)
local notation "I₂" => 𝓘(ℝ,ℂ)
local notation "τ" => BookWCrossSupportClock

local instance : ChartedSpace ℂ BookRoundSphere := bookRoundSphereChartedSpace
local instance : IsManifold I₂ ∞ BookRoundSphere := bookRoundSphere_real_isManifold

/-- Affine inward physical moment cannot have a native differentiable
one-sided lift through either actual pole of the book quotient.
This does not constrain the incoming longitude. -/
theorem bookSphereAffineHeight_no_native_right_derivative
    (γ : ℝ → BookRoundSphere) {b d ε : ℝ} (hb : b = 1 ∨ b = -1)
    (hd : d ≠ 0) (hε : 0 < ε)
    (hγ : ∀ t ∈ Icc 0 ε, bookSphereHeight (γ t) = b+t*d) :
    ¬ MDifferentiableWithinAt I₁ I₂ γ (Icc 0 ε) 0 := by
  intro hdiff
  have h0 : (0 : ℝ) ∈ Icc 0 ε := ⟨le_rfl,hε.le⟩
  have hz : bookSphereHeight (γ 0) = b := by simpa only [zero_mul,add_zero] using hγ 0 h0
  have hh : bookSphereHorizontal (γ 0) = 0 := by
    rcases hb with h|h
    · rw [(bookSphere_height_eq_northPole _).mp (hz.trans h)]
      exact bookSphereAxisPoleHorizontal.1
    · rw [(bookSphere_height_eq_southPole _).mp (hz.trans h)]
      exact bookSphereAxisPoleHorizontal.2
  let P : ℂ →L[ℝ] ℝ := mfderiv I₂ I₁ bookSphereHeight (γ 0)
  let Q : ℝ →L[ℝ] ℂ := mfderivWithin I₁ I₂ γ (Icc 0 ε) 0
  have hH : MDifferentiableAt I₂ I₁ bookSphereHeight (γ 0) :=
    bookPhysicalHeight_contMDiff.mdifferentiableAt (by simp)
  have hc : HasFDerivWithinAt (bookSphereHeight ∘ γ) (P.comp Q) (Icc 0 ε) 0 :=
    (hH.hasMFDerivAt.comp_hasMFDerivWithinAt 0 hdiff.hasMFDerivWithinAt).hasFDerivWithinAt
  have hcomp : P.comp Q = 0 := by
    apply ContinuousLinearMap.ext
    intro u
    change P (Q u) = (0 : ℝ)
    exact bookSpherePhysicalHeight_critical_axis (γ 0) hh (Q u)
  have hZ : HasFDerivWithinAt (fun t : ℝ => b+t*d) (0 : ℝ →L[ℝ] ℝ) (Icc 0 ε) 0 :=
    (hc.congr_fderiv hcomp).congr' (fun t ht => (hγ t ht).symm) h0
  have hA : HasFDerivWithinAt (fun t : ℝ => b+t*d) (toSpanSingleton ℝ d) (Icc 0 ε) 0 := by
    simpa only [id_eq,one_mul] using
      (((hasDerivAt_id (0 : ℝ)).mul_const d).const_add b).hasFDerivAt.hasFDerivWithinAt
  have he := (uniqueDiffOn_Icc hε 0 h0).eq hZ hA
  have h := congrArg (fun L : ℝ →L[ℝ] ℝ => L 1) he
  exact hd (by simpa only [zero_apply,toSpanSingleton_apply,one_smul] using h.symm)

def bookSpherePoleHeightValue (south : Bool) : ℝ := if south then -1 else 1

local notation "b₀" => bookSpherePoleHeightValue

theorem bookSpherePoleHeightValue_mem (south : Bool) : b₀ south ∈ Icc (-1 : ℝ) 1 := by
  cases south <;> simp [bookSpherePoleHeightValue]

def bookSpherePoleAffineLabel (south : Bool) (b : BookHeight) (s : τ) : BookHeight :=
  ⟨(1-s.val)*b₀ south+s.val*b.val,by
    have h := bookSpherePoleHeightValue_mem south
    refine ⟨?_,?_⟩
    · calc
        _ = (1-s.val)*(-1)+s.val*(-1) := by ring
        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left h.1 (sub_nonneg.mpr s.property.2))
          (mul_le_mul_of_nonneg_left b.property.1 s.property.1)
    · calc
        _ ≤ (1-s.val)*1+s.val*1 :=
          add_le_add (mul_le_mul_of_nonneg_left h.2 (sub_nonneg.mpr s.property.2))
            (mul_le_mul_of_nonneg_left b.property.2 s.property.1)
        _ = _ := by ring⟩

local notation "ℓ" => bookSpherePoleAffineLabel

theorem bookSpherePoleAffineLabel_continuous (south : Bool) (b : BookHeight) : Continuous (ℓ south b) :=
  (((continuous_const.sub continuous_subtype_val).mul_const (b₀ south)).add
    (continuous_subtype_val.mul_const b.val)).subtype_mk _

/-- An actual continuous comparison curve, from a physical pole to
any different height, obtained from the original w-level using the
already verified actual signed moment homeomorphism. -/
def bookSpherePoleAffineSpoke (south : Bool) (b : BookHeight) (u : BookUnitPhase) (s : τ) :
    BookRoundSphere :=
  bookAuthorDiagonalSphereHomeomorph (bookAuthorOrbitProjection
    (bookAuthorPolarRepresentative (u,ℓ south b s)))

local notation "Γ" => bookSpherePoleAffineSpoke

theorem bookSpherePoleAffineSpoke_continuous (south : Bool) (b : BookHeight) (u : BookUnitPhase) :
    Continuous (Γ south b u) := by
  have hPair : Continuous (fun s : τ => (u,ℓ south b s)) :=
    continuous_const.prodMk (bookSpherePoleAffineLabel_continuous south b)
  exact bookAuthorDiagonalSphereHomeomorph.continuous.comp
    ((show Continuous bookAuthorOrbitProjection from continuous_quotient_mk').comp
      (bookAuthorPolarRepresentative_continuous.comp hPair))

theorem bookSpherePoleAffineSpoke_moment (south : Bool) (b : BookHeight) (u : BookUnitPhase) (s : τ) :
    bookSphereHeight (Γ south b u s) = (1-s.val)*b₀ south+s.val*b.val := by
  unfold bookSpherePoleAffineSpoke
  rw [bookAuthorDiagonalSphereHomeomorph_on_original,bookAuthorPolarRepresentative_sphere,
    bookCylinderLatitude_height]
  rfl

theorem bookSpherePoleAffineSpoke_start (south : Bool) (b : BookHeight) (u : BookUnitPhase) :
    Γ south b u bookWCrossSupportClockZero = (if south then bookSouthSpherePole else bookNorthSpherePole) := by
  have hh := bookSpherePoleAffineSpoke_moment south b u bookWCrossSupportClockZero
  change bookSphereHeight (Γ south b u bookWCrossSupportClockZero) =
    (1-0)*b₀ south+0*b.val at hh
  rw [sub_zero,one_mul,zero_mul,add_zero] at hh
  cases south
  · exact (bookSphere_height_eq_northPole _).mp hh
  · exact (bookSphere_height_eq_southPole _).mp hh

theorem bookSpherePoleAffineSpoke_no_native_right_extension
    (south : Bool) (b : BookHeight) (u : BookUnitPhase) (hb : b.val ≠ b₀ south)
    (γ : ℝ → BookRoundSphere)
    (hγ : ∀ (s : ℝ) (hs : s ∈ Icc 0 1), γ s = Γ south b u ⟨s,hs⟩) :
    ¬ MDifferentiableWithinAt I₁ I₂ γ (Icc 0 1) 0 := by
  have hb₀ : b₀ south = 1 ∨ b₀ south = -1 := by cases south <;> simp [bookSpherePoleHeightValue]
  apply bookSphereAffineHeight_no_native_right_derivative γ hb₀ (sub_ne_zero.mpr hb) zero_lt_one
  intro s hs
  rw [hγ s hs,bookSpherePoleAffineSpoke_moment]
  change (1-s)*b₀ south+s*b.val = b₀ south+s*(b.val-b₀ south)
  ring

#print axioms bookSphereAffineHeight_no_native_right_derivative
#print axioms bookSpherePoleHeightValue_mem
#print axioms bookSpherePoleAffineLabel_continuous
#print axioms bookSpherePoleAffineSpoke_continuous
#print axioms bookSpherePoleAffineSpoke_moment
#print axioms bookSpherePoleAffineSpoke_start
#print axioms bookSpherePoleAffineSpoke_no_native_right_extension
end CannasHarness.Chapter29LiteralBookSphereAffinePoleObstruction
