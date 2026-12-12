import CannasHarness.Chapter28ActualPrimitiveCircleAmbientJet
import CannasHarness.Chapter28ActualStockPeriodOneCircleRestriction

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 13000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Function Set Filter Topology Module
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualPrimitiveRestrictedCircleLevels
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27GeneralConvexity
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualMarkedStabilizerDiskFromLinearSlice
open CannasHarness.Chapter28ActualStockStabilizerNativeKernel
open CannasHarness.Chapter28ActualStockPeriodOneCircleRestriction
open CannasHarness.Chapter28ActualPrimitiveCircleAmbientJet

variable {I J N:Type} [Fintype I] [Fintype N]
local notation "G" => (N→Circle)
local notation "D" => CircleProductModel N
local notation "T" => (I→Circle)
local notation "G₁" => (Fin 1→Circle)
local notation "D₁" => CircleProductModel (Fin 1)
local notation "Iɢ" => 𝓘(ℝ,D)
local notation "I₁" => 𝓘(ℝ,D₁)
local instance stockAtlas : ChartedSpace D G := standardCircleProductChartedSpace N
local instance stockLie : LieGroup Iɢ ∞ G := standardCircleProductLieGroup N
local instance scalarAtlas : ChartedSpace D₁ G₁ := standardCircleProductChartedSpace (Fin 1)
local instance scalarLie : LieGroup I₁ ∞ G₁ := standardCircleProductLieGroup (Fin 1)

/-- The true rank-one stock subgroup homomorphism for the actual
original integer direction used in the local maximum proof. -/
def actualMarkedClockHom (C:Basis (I⊕J) ℤ (N→ℤ)) (z:I→ℤ) : G₁→*G :=
  actualStockIntegerCircle (actualMarkedAmbientCocharacter C z)

theorem actualMarkedClockHom_smooth (C:Basis (I⊕J) ℤ (N→ℤ)) (z:I→ℤ) :
    ContMDiff I₁ Iɢ ∞ (actualMarkedClockHom C z) :=
  actualStockIntegerCircle_smooth (actualMarkedAmbientCocharacter C z)

theorem actualMarkedClockHom_period_line (C:Basis (I⊕J) ℤ (N→ℤ)) (z:I→ℤ) (t:ℝ) :
    actualMarkedClockHom C z (actualTorusPeriodization (t • (1:Fin 1→ℝ)))=
      actualMarkedActiveDiskMonomial C (actualOriginalStockCircleLine (realIntegerLatticePoint z) t) := by
  rw [actualMarkedAmbient_cocharacter_line]
  funext j
  exact actualStockIntegerCircle_period (actualMarkedAmbientCocharacter C z) t j

theorem actualMarkedClockHom_native_velocity (C:Basis (I⊕J) ℤ (N→ℤ)) (z:I→ℤ) :
    restrictionDerivative («D»:=D) (D':=D₁) (actualMarkedClockHom C z) actualStockCirclePeriodGenerator=
      actualMarkedAmbientCircleVelocity C z :=
  actualStockIntegerCircle_native_generator (actualMarkedAmbientCocharacter C z)

variable {M:Type}

theorem actualMarkedClock_scalarMoment_eq
    (C:Basis (I⊕J) ℤ (N→ℤ)) (z:I→ℤ) (μ:M→D→L[ℝ]ℝ) (q:M) :
    restrictedMoment (D':=D₁) μ (actualMarkedClockHom C z) q actualStockCirclePeriodGenerator=
      μ q (actualMarkedAmbientCircleVelocity C z) :=
  congrArg (μ q) (actualMarkedClockHom_native_velocity C z)

variable [TopologicalSpace M]

/-- Same scalar fibers and ambient upper/lower approach closures,
literally, with no connectedness or local constancy inferred.
This is the compatibility needed to attach a restored Chap. 27
certificate to the very same positive primitive moment heights. -/
theorem actualMarkedClock_scalarLevel_and_sideClosures
    (C:Basis (I⊕J) ℤ (N→ℤ)) (z:I→ℤ) (μ:M→D→L[ℝ]ℝ) (r:ℝ) :
    let f := fun q:M↦μ q (actualMarkedAmbientCircleVelocity C z)
    let f₁ := fun q:M↦restrictedMoment (D':=D₁) μ (actualMarkedClockHom C z) q actualStockCirclePeriodGenerator
    (f₁ ⁻¹' {r}=f ⁻¹' {r}) ∧
      closure {q:M|r<f₁ q}=closure {q:M|r<f q} ∧
      closure {q:M|f₁ q<r}=closure {q:M|f q<r} := by
  dsimp only
  simp only [actualMarkedClock_scalarMoment_eq,true_and]

variable {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- The exact scalar restriction is the genuine original action,
fixes the actual original point, and satisfies the actual moment
equations using its nonzero normalized clock vector. -/
theorem actualMarkedClock_originalCircle_data
    (ψ:SmoothAction D G E M) (p:M) (C:Basis (I⊕J) ℤ (N→ℤ))
    (χ:ψ.stabilizer p≃*T) (hMark:∀c:T,(χ.symm c).val=actualMarkedActiveDiskMonomial C c)
    (Ω:SymplecticForm E M) (μ:M→D→L[ℝ]ℝ) (hψ:ψ.IsSymplectic Ω) (hμ:IsMomentMap ψ Ω μ) (z:I→ℤ) :
    let f := actualMarkedClockHom C z
    let ψ₁ := restrictedAction ψ f (actualMarkedClockHom_smooth C z)
    let μ₁ := restrictedMoment (D':=D₁) μ f
    ψ₁.IsSymplectic Ω ∧ IsMomentMap ψ₁ Ω μ₁ ∧ (∀g:G₁,ψ₁.action g p=p) ∧
      (finrank ℝ D₁=1) ∧ actualStockCirclePeriodGenerator≠0 := by
  dsimp only
  refine ⟨restricted_symplectic ψ _ _ Ω hψ,restricted_isMomentMap ψ _ _ Ω μ hμ,
    ?_,?_,actualStockCirclePeriodGenerator_ne_zero⟩
  · intro g
    obtain ⟨t,ht⟩ := periodOneCircle_surjective_open.1 (g 0)
    have h : g=actualTorusPeriodization (t • (1:Fin 1→ℝ)) := by
      funext j
      have h0 : j=0 := Subsingleton.elim _ _
      subst j
      change g 0=periodOneCircle (t*1)
      rw [mul_one,ht]
    change ψ.action (actualMarkedClockHom C z g) p=p
    rw [h,actualMarkedClockHom_period_line,←hMark]
    exact (χ.symm (actualOriginalStockCircleLine (realIntegerLatticePoint z) t)).property
  · simp [CircleProductModel,Module.finrank_pi_fintype]

#print axioms actualMarkedClockHom_native_velocity
#print axioms actualMarkedClock_scalarLevel_and_sideClosures
#print axioms actualMarkedClock_originalCircle_data
end CannasHarness.Chapter28ActualPrimitiveRestrictedCircleLevels
