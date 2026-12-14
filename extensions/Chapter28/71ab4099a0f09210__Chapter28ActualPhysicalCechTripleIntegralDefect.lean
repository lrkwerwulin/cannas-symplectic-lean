import CannasHarness.Chapter28ActualIntegralPhysicalAffine
import CannasHarness.Chapter28ActualRelativeAffineSlope

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 12000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function
open scoped ContDiff Topology
namespace CannasHarness.Chapter28ActualPhysicalCechTripleIntegralDefect
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualStockPeriodActionJet
open CannasHarness.Chapter28ActualStockPeriodExponentialJet
open CannasHarness.Chapter28ActualPhysicalGeneratingPotentialTransport
open CannasHarness.Chapter28ActualPhysicalPeriodAngleDifference
open CannasHarness.Chapter28ActualPhysicalGaugeWithinGradient
open CannasHarness.Chapter28ActualPhysicalGaugeAngleEquiv
open CannasHarness.Chapter28ActualPhysicalPotentialPeriodCalibration
open CannasHarness.Chapter28ActualRelativeAffineSlope
open CannasHarness.Chapter28ActualIntegralPhysicalAffine

variable {ι N : Type} [Fintype N]
local notation "V" => (CircleProductModel N →L[ℝ] ℝ)
local notation "A" => (N → ℝ)
local notation "G" => (N → Circle)

def actualPair (P : Set V) (U : ι → Set V) (i j : ι) : Set V :=
  P ∩ (U i ∩ U j)

def actualTriple (P : Set V) (U : ι → Set V) (i j k : ι) : Set V :=
  P ∩ (U i ∩ (U j ∩ U k))

def actualQuad (P : Set V) (U : ι → Set V) (i j k l : ι) : Set V :=
  P ∩ (U i ∩ (U j ∩ (U k ∩ U l)))

/-- Unit-phase-normalized real original potentials, using one
fixed period-one marking. Only true attained intersections are
constrained, including higher intersections and repeated indices. -/
structure ActualPhysicalOrderedCechPotentials (P : Set V) (U : ι → Set V) where
  scalar : ι → ι → V → ℝ
  smooth : ∀ i j, ContDiffOn ℝ ∞ (scalar i j) (actualPair P U i j)
  original_cocycle : ∀ i j k, ∀ v ∈ actualTriple P U i j k,
    actualPhysicalPotentialPhase (actualPair P U i k) (scalar i k) 1 v =
      actualPhysicalPotentialPhase (actualPair P U j k) (scalar j k) 1 v *
        actualPhysicalPotentialPhase (actualPair P U i j) (scalar i j) 1 v

/-- Each actual preconnected triple determines one integral
affine coefficient at the fixed physical origin. Both the
real scalar and the integral angle slope are proved, not assumed. -/
theorem exists_actualPhysicalCechTripleIntegralDefect
    (P : Set V) (U : ι → Set V) (hP : Convex ℝ P) (hi : (interior P).Nonempty)
    (ho : ∀ i, IsOpen (U i))
    (F : ActualPhysicalOrderedCechPotentials P U) (i j k : ι)
    (hC : IsPreconnected (actualTriple P U i j k)) (q : V) (hq : q ∈ actualTriple P U i j k) :
    ∃ a : IntegralPhysicalAffine N, EqOn (fun v ↦ F.scalar i j v + F.scalar j k v - F.scalar i k v)
      (actualIntegralAffineEval a) (actualTriple P U i j k) := by
  let Q := actualTriple P U i j k
  let ai := actualPhysicalGaugeAngle (actualPair P U i j) (F.scalar i j)
  let aj := actualPhysicalGaugeAngle (actualPair P U j k) (F.scalar j k)
  let ak := actualPhysicalGaugeAngle (actualPair P U i k) (F.scalar i k)
  have hqi : Q ⊆ actualPair P U i j := fun _ hv ↦ ⟨hv.1,hv.2.1,hv.2.2.1⟩
  have hqj : Q ⊆ actualPair P U j k := fun _ hv ↦ ⟨hv.1,hv.2.2⟩
  have hqk : Q ⊆ actualPair P U i k := fun _ hv ↦ ⟨hv.1,hv.2.1,hv.2.2.2⟩
  have hc (i' j' : ι) : ContinuousOn
      (actualPhysicalGaugeAngle (actualPair P U i' j') (F.scalar i' j')) (actualPair P U i' j') :=
    (actualPhysicalGaugeAngle_contDiffOn _ _ ((uniqueDiffOn_convex hP hi).inter ((ho i').inter (ho j')))
      (F.smooth i' j')).continuousOn
  have hPhase (v : V) (hv : v ∈ Q) : (1:G) * actualStockPeriodExp (ai v + aj v) =
      1 * actualStockPeriodExp (ak v) := by
    have h := F.original_cocycle i j k v hv
    simp only [actualPhysicalPotentialPhase,one_mul] at h
    rw [one_mul,one_mul,actualStockPeriodExp_add,mul_comm]
    exact h.symm
  obtain ⟨hPdiff,hAdiff⟩ := actualOriginalPhysicalPeriodAngleDifference_constant Q hC q hq
    (fun v ↦ ai v + aj v) ak (((hc i j).mono hqi).add ((hc j k).mono hqj)) ((hc i k).mono hqk) 1 1 hPhase
  let κ := ai q + aj q - ak q
  have he : actualStockPeriodExp κ = (1:G) := by simpa only [div_one] using hPdiff
  have hInt (n : N) : κ n ∈ range (Int.cast : ℤ → ℝ) := by
    simpa only [sub_zero] using actualOriginalStockPeriodExp_eq_integerDifference κ (0:A)
      (he.trans actualStockPeriodExp_zero.symm) n
  choose kZ hkZ using hInt
  have hk' : actualIntegerAngle kZ = κ := funext hkZ
  let d := fun v ↦ F.scalar i j v + F.scalar j k v - F.scalar i k v
  let L := actualOriginalPhysicalAngleCovector κ
  have hD (i' j' : ι) (hs : Q ⊆ actualPair P U i' j') (v : V) (hv : v ∈ Q) :
      HasFDerivWithinAt (F.scalar i' j') (actualOriginalPhysicalAngleCovector
        (actualPhysicalGaugeAngle (actualPair P U i' j') (F.scalar i' j') v)) Q v :=
    (actualPhysicalScalar_hasFDerivWithinAt_covector _ _ _
      ((F.smooth i' j').differentiableOn (by simp) _ (hs hv))).mono hs
  have hd (v : V) (hv : v ∈ Q) : HasFDerivWithinAt d L Q v := by
    have h := ((hD i j hqi v hv).add (hD j k hqj v hv)).sub (hD i k hqk v hv)
    have ho' : ai v + aj v - ak v = κ := hAdiff hv
    rw [←actualOriginalPhysicalAngleEquiv_apply,←actualOriginalPhysicalAngleEquiv_apply,
      ←actualOriginalPhysicalAngleEquiv_apply,←_root_.map_add,←_root_.map_sub] at h
    change HasFDerivWithinAt d ((actualOriginalPhysicalAngleEquiv (N:=N)) (ai v+aj v-ak v)) Q v at h
    rw [ho',actualOriginalPhysicalAngleEquiv_apply] at h
    exact h
  have ha := actualRelativeConstantWithinSlope_affine P (U i ∩ (U j ∩ U k)) hP hi
    ((ho i).inter ((ho j).inter (ho k))) hC q hq d L hd
  refine ⟨⟨kZ,d q-L q⟩,?_⟩
  intro v hv
  change d v = d q - L q + actualOriginalPhysicalAngleCovector (actualIntegerAngle kZ) v
  rw [hk']
  exact (ha hv).trans (by change d q + L (v-q) = d q - L q + L v; rw [_root_.map_sub]; abel)

/-- The coefficient exists on every ordered triple; an empty
triple imposes no fake equality or chosen anchor. Convex cuts
give the required true preconnectedness. -/
theorem exists_actualPhysicalCechIntegralDefects
    (P : Set V) (U : ι → Set V) (hP : Convex ℝ P) (hi : (interior P).Nonempty)
    (ho : ∀ i, IsOpen (U i)) (hc : ∀ i, Convex ℝ (U i))
    (F : ActualPhysicalOrderedCechPotentials P U) :
    ∃ d : ι → ι → ι → IntegralPhysicalAffine N, ∀ i j k,
      EqOn (fun v ↦ F.scalar i j v + F.scalar j k v - F.scalar i k v)
        (actualIntegralAffineEval (d i j k)) (actualTriple P U i j k) := by
  classical
  have h (i j k : ι) : ∃ a : IntegralPhysicalAffine N,
      EqOn (fun v ↦ F.scalar i j v + F.scalar j k v - F.scalar i k v)
        (actualIntegralAffineEval a) (actualTriple P U i j k) := by
    by_cases hQ : (actualTriple P U i j k).Nonempty
    · obtain ⟨q,hq⟩ := hQ
      exact exists_actualPhysicalCechTripleIntegralDefect P U hP hi ho F i j k
        ((hP.inter ((hc i).inter ((hc j).inter (hc k)))).isPreconnected) q hq
    · exact ⟨0,fun v hv ↦ False.elim (hQ ⟨v,hv⟩)⟩
  choose d hd using h
  exact ⟨d,hd⟩

#print axioms exists_actualPhysicalCechTripleIntegralDefect
#print axioms exists_actualPhysicalCechIntegralDefects
end CannasHarness.Chapter28ActualPhysicalCechTripleIntegralDefect
