import CannasHarness.Chapter24ActualEquivariantGeneratorDerivative
import CannasHarness.Chapter24ActualNormalResidualDualDescended

/-! Cannas §24.3 b010: when the first smooth reduction is genuinely
provided on the actual first level and orbit quotient, the same
residual map satisfies the original Hamilton differential identity. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
noncomputable section
open Set Function Filter Topology Manifold
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch24ActualNormalResidualHamiltonian

open Ch22OrbitStabilizer Ch24NativeNormalResidualDual
open Ch24ActualEquivariantGenerator Chapter24ActualNormalOrbitStages

variable {C D E F G M : Type}
  [NormedAddCommGroup C] [NormedSpace ℝ C]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  (N : Subgroup G) [N.Normal] [ChartedSpace C N]
  [ChartedSpace F (G ⧸ N)] [LieGroup 𝓘(ℝ,F) ∞ (G ⧸ N)]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  (e : NativeNormalExactDifferential N C D F)
  (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
  (μ : M → D →L[ℝ] ℝ) (hm : IsMomentMap ψ w μ)

local notation "L" => firstZeroLevel N e ψ w μ hm

abbrev firstLevelType : Type := (L : Set M)

abbrev firstQuotientType : Type :=
  letI : MulAction G M := asMulAction ψ
  FirstOrbitQuotient N L

local notation "P" => firstLevelType N e ψ w μ hm
local notation "Q" => firstQuotientType N e ψ w μ hm
local notation "fres" => descendedResidualFunctional N e ψ w μ hm
local notation "dπ" => quotientIdentityDerivative (D := D) (F := F) N

/-- Actual inclusion of the already constructed first zero level. -/
def firstInclusion : P → M := Subtype.val

/-- Actual first orbit quotient map, not a substituted submersion. -/
def firstProjection : P → Q := by
  letI : MulAction G M := asMulAction ψ
  exact Quotient.mk (MulAction.orbitRel N L)

theorem firstProjection_surjective : Surjective (firstProjection N e ψ w μ hm) := by
  letI : MulAction G M := asMulAction ψ
  exact Quotient.exists_rep

local notation "j" => firstInclusion N e ψ w μ hm
local notation "q" => firstProjection N e ψ w μ hm

variable (A B : Type)
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [ChartedSpace A (firstLevelType N e ψ w μ hm)]
  [ChartedSpace B (firstQuotientType N e ψ w μ hm)]
  [IsManifold 𝓘(ℝ,B) ∞ (firstQuotientType N e ψ w μ hm)]

/-- Given geometry of the genuine first smooth reduction; the
residual moment equation is deliberately not a field. -/
structure GivenActualFirstSmoothReduction where
  levelSmoothManifold : IsManifold 𝓘(ℝ,A) ∞ P
  inclusionSmooth : ContMDiff 𝓘(ℝ,A) 𝓘(ℝ,E) ∞ j
  projectionSmooth : ContMDiff 𝓘(ℝ,A) 𝓘(ℝ,B) ∞ q
  onLevelActionSmooth :
    letI : MulAction G M := asMulAction ψ
    ContMDiff (𝓘(ℝ,D).prod 𝓘(ℝ,A)) 𝓘(ℝ,A) ∞ (fun p : G × P ↦ p.1 • p.2)
  onQuotientActionSmooth :
    letI : MulAction G M := asMulAction ψ
    letI : MulAction (G ⧸ N) Q := residualAction N
    ContMDiff (𝓘(ℝ,F).prod 𝓘(ℝ,B)) 𝓘(ℝ,B) ∞ (fun p : (G ⧸ N) × Q ↦ p.1 • p.2)
  projectionTangentSurj : ∀ p : P, Surjective (mfderiv 𝓘(ℝ,A) 𝓘(ℝ,B) q p)
  localSection : ∀ y : Q, ∃ s : Q → P, ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,A) ∞ s y ∧ q ∘ s =ᶠ[𝓝 y] id
  reducedForm : SymplecticForm B Q
  reducedPullback : Form.pullback (E := A) q reducedForm.form = Form.pullback (E := A) j w.form

variable {A B}
variable (r : GivenActualFirstSmoothReduction N e ψ w μ hm A B)

def actualOnLevelAction : SmoothAction D G A P := by
  letI : MulAction G M := asMulAction ψ
  exact ⟨fun g p ↦ g • p,one_smul G,mul_smul,r.onLevelActionSmooth⟩

def actualOnFirstQuotientAction : SmoothAction F (G ⧸ N) B Q := by
  letI : MulAction G M := asMulAction ψ
  letI : MulAction (G ⧸ N) Q := residualAction N
  exact ⟨fun g p ↦ g • p,one_smul (G ⧸ N),mul_smul,r.onQuotientActionSmooth⟩

local notation "α" => actualOnLevelAction N e ψ w μ hm r
local notation "β" => actualOnFirstQuotientAction N e ψ w μ hm r

theorem genuineLevelInclusionGenerator (X : D) (p : P) :
    mfderiv 𝓘(ℝ,A) 𝓘(ℝ,E) j p ((α).fundamental X p) = ψ.fundamental X (j p) := by
  have h := generatorDerivativeAlongEquivariantHom (MonoidHom.id G)
    (show ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,D) ∞ id from contMDiff_id)
    α ψ j r.inclusionSmooth (fun _ _ ↦ rfl) X p
  change mfderiv 𝓘(ℝ,A) 𝓘(ℝ,E) j p ((α).fundamental X p) =
    ψ.fundamental (mfderiv 𝓘(ℝ,D) 𝓘(ℝ,D) id (1 : G) X) (j p) at h
  rw [mfderiv_id] at h
  exact h

/-- The residual generator is the native fundamental field at dπ(X)
under the actual first quotient projection. -/
theorem genuineFirstProjectionGenerator (X : D) (p : P) :
    mfderiv 𝓘(ℝ,A) 𝓘(ℝ,B) q p ((α).fundamental X p) =
      (β).fundamental (dπ X) (q p) := by
  refine generatorDerivativeAlongEquivariantHom (QuotientGroup.mk' N) e.smoothProjection
    α β q r.projectionSmooth ?_ X p
  letI : MulAction G M := asMulAction ψ
  letI : MulAction (G ⧸ N) Q := residualAction N
  exact fun g x ↦ (residualAction_mk N g x).symm

private theorem literalMomentComponentFactor (X : D) (p : P) :
    fres (q p) (dπ X) = μ (j p) X :=
  DFunLike.congr_fun (ambientResidualFunctional_factor N μ e.surjProjection e.kerProjection p.val p.property) X

include r in
/-- The actual previously constructed map is smooth by the supplied
local sections, not by postulating smoothness of another map. -/
theorem actualResidualFunctional_smooth :
    ContMDiff 𝓘(ℝ,B) 𝓘(ℝ,F →L[ℝ] ℝ) ∞ fres := by
  have hcomp : ContMDiff 𝓘(ℝ,A) 𝓘(ℝ,F →L[ℝ] ℝ) ∞ (fres ∘ q) :=
    (ambientResidualFunctional_smooth N μ e.surjProjection hm.smooth).comp r.inclusionSmooth
  intro y
  obtain ⟨s,hs,he⟩ := r.localSection y
  apply (hcomp.contMDiffAt.comp y hs).congr_of_eventuallyEq
  filter_upwards [he] with y hy
  exact (congrArg fres hy).symm

private theorem reducedPullback_pair (p : P) (u v : A) :
    r.reducedForm.form.eval₂ (q p) (mfderiv 𝓘(ℝ,A) 𝓘(ℝ,B) q p u)
      (mfderiv 𝓘(ℝ,A) 𝓘(ℝ,B) q p v) =
    w.form.eval₂ (j p) (mfderiv 𝓘(ℝ,A) 𝓘(ℝ,E) j p u)
      (mfderiv 𝓘(ℝ,A) 𝓘(ℝ,E) j p v) := by
  let dq : A →L[ℝ] B := mfderiv 𝓘(ℝ,A) 𝓘(ℝ,B) q p
  let dj : A →L[ℝ] E := mfderiv 𝓘(ℝ,A) 𝓘(ℝ,E) j p
  have h := congrArg (fun t : Form A P 2 ↦ t.eval₂ p u v) r.reducedPullback
  change r.reducedForm.form (q p) (dq ∘ ![u,v]) =
    w.form (j p) (dj ∘ ![u,v]) at h
  have hq : dq ∘ ![u,v] = ![dq u,dq v] := by funext i; fin_cases i <;> rfl
  have hj : dj ∘ ![u,v] = ![dj u,dj v] := by funext i; fin_cases i <;> rfl
  rw [hq,hj] at h
  exact h

/-- Conditional on genuine first smooth reduction data, the actual
descended functional obeys the residual Hamilton differential equation. -/
theorem residualHamiltonDifferential (Y : F) (y : Q) (v : B) :
    mfderiv 𝓘(ℝ,B) 𝓘(ℝ,ℝ) (fun p ↦ fres p Y) y v =
      r.reducedForm.form.eval₂ y ((β).fundamental Y y) v := by
  obtain ⟨p,rfl⟩ := firstProjection_surjective N e ψ w μ hm y
  obtain ⟨X,rfl⟩ := e.surjProjection Y
  obtain ⟨u,rfl⟩ := r.projectionTangentSurj p v
  let Å : Q → ℝ := fun z ↦ fres z (dπ X)
  let Ω : M → ℝ := fun z ↦ μ z X
  have hsA : ContMDiff 𝓘(ℝ,B) 𝓘(ℝ,ℝ) ∞ Å :=
    (ContinuousLinearMap.apply ℝ ℝ (dπ X)).contMDiff.comp
      (actualResidualFunctional_smooth N e ψ w μ hm r)
  have hsO : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ Ω :=
    (ContinuousLinearMap.apply ℝ ℝ X).contMDiff.comp hm.smooth
  have dA := mfderiv_comp (I := 𝓘(ℝ,A)) (I' := 𝓘(ℝ,B)) (I'' := 𝓘(ℝ,ℝ)) p
    (hsA.mdifferentiableAt (by simp)) (r.projectionSmooth.mdifferentiableAt (by simp))
  have dO := mfderiv_comp (I := 𝓘(ℝ,A)) (I' := 𝓘(ℝ,E)) (I'' := 𝓘(ℝ,ℝ)) p
    (hsO.mdifferentiableAt (by simp)) (r.inclusionSmooth.mdifferentiableAt (by simp))
  have fEq : Å ∘ q = Ω ∘ j := funext (literalMomentComponentFactor N e ψ w μ hm X)
  rw [fEq] at dA
  have he := DFunLike.congr_fun (dA.symm.trans dO) u
  have hpair := reducedPullback_pair N e ψ w μ hm r p ((α).fundamental X p) u
  rw [genuineLevelInclusionGenerator,genuineFirstProjectionGenerator] at hpair
  exact he.trans ((hm.hamiltonian X (j p) (mfderiv 𝓘(ℝ,A) 𝓘(ℝ,E) j p u)).trans hpair.symm)

/-- The resulting native moment-map predicate uses the actual prior
descended functional and the actual residual quotient-group action. -/
theorem actualResidualFunctional_isMomentMap : IsMomentMap β r.reducedForm fres :=
  ⟨actualResidualFunctional_smooth N e ψ w μ hm r,
    residualHamiltonDifferential N e ψ w μ hm r,
    descendedResidualFunctional_equivariant N e ψ w μ hm⟩

#print axioms firstProjection_surjective
#print axioms genuineLevelInclusionGenerator
#print axioms genuineFirstProjectionGenerator
#print axioms actualResidualFunctional_smooth
#print axioms residualHamiltonDifferential
#print axioms actualResidualFunctional_isMomentMap
end CannasHarness.Smooth.Ch24ActualNormalResidualHamiltonian

