import CannasHarness.Chapter28ActualMarkedHaarSliceForm
import CannasHarness.Chapter13FixedPolar

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 9800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module
open LinearMap (BilinForm)
open scoped ContDiff Manifold InnerProductSpace
namespace CannasHarness.Chapter28ActualMarkedHaarInvariantPolar
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27InvariantMetric
open CannasHarness.Smooth.Ch27MetricCopy
open CannasHarness.Smooth.Ch13FixedPolar
open CannasHarness.Smooth.Ch13PairingOperator
open CannasHarness.Smooth.Ch13PolarOperatorRoot
open CannasHarness.Smooth.Ch13PolarRootAlgebra
open CannasHarness.Chapter28ActualMarkedHaarSliceForm
open CannasHarness.Chapter28ActualHaarInvariantTransverseCutoff

variable {W H : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [Group H] [TopologicalSpace H] [CompactSpace H] [IsTopologicalGroup H]
variable (ρ : H→*(W≃L[ℝ]W)) (hρ : Continuous (fun g : H↦(ρ g).toContinuousLinearMap))
variable (B : BilinForm ℝ W)
local notation "F" => MetricCopy (actualHaarMetric ρ hρ)
local notation "σ" => actualMarkedHaarSliceRep ρ hρ
local notation "β" => actualMarkedHaarSliceForm ρ hρ B

/-- The true restricted original form as a fixed Riesz operator
on the ACTUAL Haar metric of the SAME slice W. -/
def actualMarkedHaarSliceOperator : Op F := operatorOfBilinear β

local notation "A" => actualMarkedHaarSliceOperator ρ hρ B

theorem actualMarkedHaarSliceOperator_skew (hB : B.IsAlt) : SkewOp A := by
  have ha := actualMarkedHaarSliceForm_alternating ρ hρ B hB
  intro u v
  calc
    ⟪A u,v⟫_ℝ=β u v := operatorOfBilinear_pair β u v
    _= -(β v u) := (ha.neg_eq v u).symm
    _= -⟪A v,u⟫_ℝ := congrArg Neg.neg (operatorOfBilinear_pair β v u).symm
    _= -⟪u,A v⟫_ℝ := congrArg Neg.neg (real_inner_comm u (A v))

theorem actualMarkedHaarSliceOperator_injective (hB : B.Nondegenerate) : Injective A :=
  operatorOfBilinear_injective β (actualMarkedHaarSliceForm_nondegenerate ρ hρ B hB).1

/-- The actual Riesz representative commutes with every element
of the entire original stabilizer: this follows from invariance
of the actual Haar metric and the original restricted form. -/
theorem actualMarkedHaarSliceOperator_commutes
    (hB : ∀ (g : H)(u v : W),B (ρ g u) (ρ g v)=B u v) (g : H) (u : F) :
    A (σ g u)=σ g (A u) := by
  apply ext_inner_right ℝ
  intro v
  obtain ⟨w,rfl⟩ := (σ g).surjective v
  calc
    ⟪A (σ g u),σ g w⟫_ℝ=β (σ g u) (σ g w) :=
      operatorOfBilinear_pair β _ _
    _=β u w := actualMarkedHaarSliceForm_invariant ρ hρ B hB g u w
    _=⟪A u,w⟫_ℝ := (operatorOfBilinear_pair β _ _).symm
    _=⟪σ g (A u),σ g w⟫_ℝ := (actualMarkedHaarSliceRep_inner ρ hρ g _ _).symm

/-- Actual compatible complex endomorphism, on a separate
metric copy canonically equivalent to the original W. -/
def actualMarkedHaarSliceJ : Op F := polarJ A

local notation "J" => actualMarkedHaarSliceJ ρ hρ B

theorem actualMarkedHaarSliceJ_square (ha : B.IsAlt) (hn : B.Nondegenerate) (u : F) : J (J u)= -u :=
  (polarJ_spec A (actualMarkedHaarSliceOperator_skew ρ hρ B ha)
    (actualMarkedHaarSliceOperator_injective ρ hρ B hn)).1 u

theorem actualMarkedHaarSliceJ_compatible (ha : B.IsAlt) (hn : B.Nondegenerate) :
    (∀ u v : F,β u (J v)=β v (J u)) ∧ (∀ u : F,u≠0→0<β u (J u)) := by
  have hs := actualMarkedHaarSliceOperator_skew ρ hρ B ha
  have hi := actualMarkedHaarSliceOperator_injective ρ hρ B hn
  have hP : SymmetricPositive (positiveFactor A) := root_positive (normalOp A) (normalOp_positive A hs hi)
  have hS (u v : F) : β u (J v)=⟪positiveFactor A u,v⟫_ℝ :=
    (operatorOfBilinear_pair β _ _).symm.trans ((polarJ_spec A hs hi).2.2.2 u v)
  refine ⟨?_,?_⟩
  · intro u v
    rw [hS,hS]
    exact (hP.1 u v).trans (real_inner_comm (positiveFactor A v) u)
  · intro u hu
    rw [hS]
    exact hP.2 u hu

/-- Genuine commutation on the full stabilizer, derived by the
functional calculus of the true positive polar factor. No
equivariant J or simultaneous diagonalization is assumed. -/
theorem actualMarkedHaarSliceJ_commutes (ha : B.IsAlt) (hn : B.Nondegenerate)
    (hB : ∀ (g : H)(u v : W),B (ρ g u) (ρ g v)=B u v) (g : H) (u : F) :
    J (σ g u)=σ g (J u) := by
  let Q : Op F := (σ g).toLinearMap.toContinuousLinearMap
  have hs := actualMarkedHaarSliceOperator_skew ρ hρ B ha
  have hi := actualMarkedHaarSliceOperator_injective ρ hρ B hn
  have hC (v : F) : A (Q v)=Q (A v) := actualMarkedHaarSliceOperator_commutes ρ hρ B hB g v
  have hN : (normalOp A).comp Q=Q.comp (normalOp A) := by
    apply ContinuousLinearMap.ext
    intro v
    change -(A (A (Q v)))=Q (-(A (A v)))
    rw [hC,hC,map_neg]
  have hPQ : (positiveFactor A).comp Q=Q.comp (positiveFactor A) :=
    root_commutes (normalOp A) Q hN
  have hinv := positive_isInvertible (positiveFactor A)
    (root_positive (normalOp A) (normalOp_positive A hs hi))
  change A ((positiveFactor A).inverse (Q u))=Q (A ((positiveFactor A).inverse u))
  rw [inverse_commutes (positiveFactor A) Q hinv hPQ u,hC]

end CannasHarness.Chapter28ActualMarkedHaarInvariantPolar
