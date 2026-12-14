import CannasHarness.Chapter28ActualPhysicalCechPrism

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 11000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Metric Function
open scoped ContDiff Topology
namespace CannasHarness.Chapter28ActualPhysicalRadialCechNormalization
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualPhysicalPotentialPeriodCalibration
open CannasHarness.Chapter28ActualPhysicalGaugeWithinGradient
open CannasHarness.Chapter28ActualIntegralPhysicalAffine
open CannasHarness.Chapter28ActualPhysicalCechTripleIntegralDefect
open CannasHarness.Chapter28ActualPhysicalCechApexContraction
open CannasHarness.Chapter28ActualPhysicalRadialCover
open CannasHarness.Chapter28ActualPhysicalCechPrism

variable {ι N : Type} [Fintype N]
local notation "V" => (CircleProductModel N →L[ℝ] ℝ)
local notation "K" => IntegralPhysicalAffine N
local notation "G" => (N → Circle)

/-- Relative restriction of a genuine potential leaves the same
literal period-one phase even at faces, provided the smaller set
still has unique within differentials. -/
theorem actualPhysicalPotentialPhase_withinRestrict_eq {Q Q' : Set V} (hSub : Q' ⊆ Q)
    (hU : UniqueDiffOn ℝ Q') (f : V → ℝ) (hf : ContDiffOn ℝ ∞ f Q) (g : G) :
    EqOn (actualPhysicalPotentialPhase Q' f g) (actualPhysicalPotentialPhase Q f g) Q' := by
  intro q hq
  have H := (((hf.differentiableOn (by simp)) q (hSub hq)).hasFDerivWithinAt.mono hSub).fderivWithin (hU q hq)
  simp only [actualPhysicalPotentialPhase,actualPhysicalGaugeAngle,Function.comp_apply,H]

theorem actualRadialPair_subset_initial_parent {P : Set V} {U : ι → Set V}
    {B : ActualPhysicalLebesgueBallCover P U} {b : V} (L : ActualPhysicalRadialLabels B b)
    (i j : ↥B.centers) :
    actualPair P B.window i j ⊆ actualPair P U (L.label 0 i) (L.label 0 j) :=
  fun _ h ↦ ⟨h.1,L.window_into_initial_parent i h.2.1,L.window_into_initial_parent j h.2.2⟩

/-- The finite correction is taken on the refined real cover.
Both affine coefficient coboundaries are calculated by the same
actual prism, not assumed on the old label system. -/
structure ActualRadialPhysicalCechNormalization {P : Set V} {U : ι → Set V}
    {B : ActualPhysicalLebesgueBallCover P U} {b : V} (L : ActualPhysicalRadialLabels B b)
    (F : ActualPhysicalOrderedCechPotentials P U) where
  defect : ι → ι → ι → K
  true_defect : ∀ i j k, EqOn (fun v ↦ F.scalar i j v + F.scalar j k v - F.scalar i k v)
    (actualIntegralAffineEval (defect i j k)) (actualTriple P U i j k)
  edge : ↥B.centers → ↥B.centers → K
  edge_formula : ∀ i j, edge i j = actualPhysicalRadialPrismCorrection L defect i j
  lattice_coboundary : ∀ i j k, (actualTriple P B.window i j k).Nonempty →
    (edge i j).1 + (edge j k).1 - (edge i k).1 = (defect (L.label 0 i) (L.label 0 j) (L.label 0 k)).1
  scalar_coboundary : ∀ i j k, (actualTriple P B.window i j k).Nonempty →
    (edge i j).2 + (edge j k).2 - (edge i k).2 = (defect (L.label 0 i) (L.label 0 j) (L.label 0 k)).2
  normalized : ActualAdditivePhysicalCech P B.window
  subtracts : ∀ i j v, normalized.scalar i j v =
    F.scalar (L.label 0 i) (L.label 0 j) v - actualIntegralAffineEval (edge i j) v
  phases_same : ∀ i j, EqOn
    (actualPhysicalPotentialPhase (actualPair P B.window i j) (normalized.scalar i j) 1)
    (actualPhysicalPotentialPhase (actualPair P B.window i j) (F.scalar (L.label 0 i) (L.label 0 j)) 1)
    (actualPair P B.window i j)

theorem exists_actualRadialPhysicalCechNormalization {P : Set V} {U : ι → Set V}
    {B : ActualPhysicalLebesgueBallCover P U} {b : V} (L : ActualPhysicalRadialLabels B b)
    (hP : Convex ℝ P) (hi : (interior P).Nonempty) (hb : b ∈ P)
    (ho : ∀ i, IsOpen (U i)) (hc : ∀ i, Convex ℝ (U i))
    (F : ActualPhysicalOrderedCechPotentials P U) :
    Nonempty (ActualRadialPhysicalCechNormalization L F) := by
  obtain ⟨d,hd⟩ := exists_actualPhysicalCechIntegralDefects P U hP hi ho hc F
  let a : ↥B.centers → ↥B.centers → K := actualPhysicalRadialPrismCorrection L d
  let S (i j : ↥B.centers) := F.scalar (L.label 0 i) (L.label 0 j)
  let T (i j : ↥B.centers) (v : V) := S i j v - actualIntegralAffineEval (a i j) v
  have hS (i j : ↥B.centers) : ContDiffOn ℝ ∞ (S i j) (actualPair P B.window i j) :=
    (F.smooth (L.label 0 i) (L.label 0 j)).mono (actualRadialPair_subset_initial_parent L i j)
  have hδ := actualPhysicalCechIntegralDefect_on_quad P U hP hi ho F.scalar d hd
  have he (i j k : ↥B.centers) (hne : (actualTriple P B.window i j k).Nonempty) :
      a i j + a j k - a i k = d (L.label 0 i) (L.label 0 j) (L.label 0 k) :=
    actualPhysicalRadialPrismCorrection_boundary L hP hb d hδ i j k hne
  refine ⟨⟨d,hd,a,fun _ _ ↦ rfl,?_,?_,⟨T,?_,?_⟩,fun _ _ _ ↦ rfl,?_⟩⟩
  · intro i j k hx
    exact congrArg Prod.fst (he i j k hx)
  · intro i j k hx
    exact congrArg Prod.snd (he i j k hx)
  · intro i j
    exact (hS i j).sub (actualIntegralAffineEval_smooth _).contDiffOn
  · intro i j k v hv
    have hCoeff := congrArg (fun r : K ↦ actualIntegralAffineEval r v) (he i j k ⟨v,hv⟩)
    have hv' : v ∈ actualTriple P U (L.label 0 i) (L.label 0 j) (L.label 0 k) :=
      ⟨hv.1,L.window_into_initial_parent i hv.2.1,L.window_into_initial_parent j hv.2.2.1,
        L.window_into_initial_parent k hv.2.2.2⟩
    rw [actualIntegralAffineEval_sub,actualIntegralAffineEval_add,←hd _ _ _ hv'] at hCoeff
    dsimp only [T,S]
    change _ = F.scalar (L.label 0 i) (L.label 0 j) v +
      F.scalar (L.label 0 j) (L.label 0 k) v - F.scalar (L.label 0 i) (L.label 0 k) v at hCoeff
    linarith only [hCoeff]
  · intro i j v hv
    exact actualIntegralAffine_sub_preservesPhase _ _ _ v
      (((uniqueDiffOn_convex hP hi).inter ((isOpen_ball : IsOpen (B.window i)).inter isOpen_ball)) v hv)
      ((hS i j).differentiableOn (by simp) v hv)

#print axioms actualPhysicalPotentialPhase_withinRestrict_eq
#print axioms actualRadialPair_subset_initial_parent
#print axioms exists_actualRadialPhysicalCechNormalization
end CannasHarness.Chapter28ActualPhysicalRadialCechNormalization
