import CannasHarness.Chapter28ActualStockAxisPhaseCocycle
import CannasHarness.Chapter28ActualOriginalAffineOverlapTwoSquaredPhases

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 18500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter Topology Metric
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualThreeBoxSquaredPhaseCocycle
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualStockSelectedAxisParameters
open CannasHarness.Chapter28ActualStockTwoAxisParameters
open CannasHarness.Chapter28ActualCircleSingularRadialFactor
open CannasHarness.Chapter28ActualTwoSquaredRadiusPhase
open CannasHarness.Chapter28ActualSecondSquaredRadiusPhase
open CannasHarness.Chapter28ActualOriginalAffineOverlapTwoSquaredPhases
open CannasHarness.Chapter28ActualStockGlobalAxisPhase
open CannasHarness.Chapter28ActualStockAxisPhaseCocycle

section Box
variable {P:Type} [TopologicalSpace P]
local notation "V" => TwoComplexParameters P

theorem actualPositiveComplexBall_nonzero_dense (r:ℝ) (hr:0<r) :
    closedBall (0:Complex) r⊆closure (closedBall (0:Complex) r∩{0}ᶜ) := by
  intro z hz
  by_cases h:z=0
  · subst z
    refine mem_closure_iff_nhds'.mpr fun W hW↦?_
    have h : ball (0:Complex) r ∩ W∈𝓝 (0:Complex) := inter_mem (ball_mem_nhds _ hr) hW
    obtain ⟨z,hz'⟩ := mem_closure_iff_nhds'.mp (dense_compl_singleton (0:Complex) 0) _ h
    exact ⟨⟨z,⟨ball_subset_closedBall hz'.1,z.property⟩⟩,hz'.2⟩
  · exact subset_closure ⟨hz,h⟩

theorem actualTwoSquaredRead_continuous (P':Type) [TopologicalSpace P'] :
    Continuous (actualTwoSquaredRead (P:=P')) := by
  change Continuous (fun x:TwoComplexParameters P'↦((x.1.1,‖x.2‖^2),‖x.1.2‖^2))
  exact ((continuous_fst.comp continuous_fst).prodMk ((continuous_norm.comp continuous_snd).pow 2)).prodMk
    ((continuous_norm.comp (continuous_snd.comp continuous_fst)).pow 2)

theorem actualClosedTwoBox_first_factorUnique (C:Set P) (r:ℝ) (hr:0<r)
    (f a b:V→Complex)
    (ha:ContinuousOn a (twoComplexRadiusBox C r r)) (hb:ContinuousOn b (twoComplexRadiusBox C r r))
    (hA:∀x∈twoComplexRadiusBox C r r,f x=x.2*a x) (hB:∀x∈twoComplexRadiusBox C r r,f x=x.2*b x) :
    EqOn a b (twoComplexRadiusBox C r r) := by
  let B := closedBall (0:Complex) r
  let S := (C×ˢB)×ˢ(B∩{0}ᶜ)
  have hE : EqOn a b S := by
    intro x hx
    exact mul_left_cancel₀ (show x.2≠0 from hx.2.2) ((hA x ⟨hx.1,hx.2.1⟩).symm.trans (hB x ⟨hx.1,hx.2.1⟩))
  have hD : twoComplexRadiusBox C r r⊆closure S := by
    dsimp only [S]
    rw [closure_prod_eq]
    exact fun _ hx↦⟨subset_closure hx.1,actualPositiveComplexBall_nonzero_dense r hr hx.2⟩
  exact hE.of_subset_closure ha hb (fun _ hx↦⟨hx.1,hx.2.1⟩) hD

theorem actualClosedTwoBox_second_factorUnique (C:Set P) (r:ℝ) (hr:0<r)
    (f a b:V→Complex)
    (ha:ContinuousOn a (twoComplexRadiusBox C r r)) (hb:ContinuousOn b (twoComplexRadiusBox C r r))
    (hA:∀x∈twoComplexRadiusBox C r r,f x=x.1.2*a x) (hB:∀x∈twoComplexRadiusBox C r r,f x=x.1.2*b x) :
    EqOn a b (twoComplexRadiusBox C r r) := by
  let B := closedBall (0:Complex) r
  let S := (C×ˢ(B∩{0}ᶜ))×ˢB
  have hE : EqOn a b S := by
    intro x hx
    exact mul_left_cancel₀ (show x.1.2≠0 from hx.1.2.2)
      ((hA x ⟨⟨hx.1.1,hx.1.2.1⟩,hx.2⟩).symm.trans (hB x ⟨⟨hx.1.1,hx.1.2.1⟩,hx.2⟩))
  have hD : twoComplexRadiusBox C r r⊆closure S := by
    dsimp only [S]
    rw [closure_prod_eq,closure_prod_eq]
    exact fun _ hx↦⟨⟨subset_closure hx.1.1,actualPositiveComplexBall_nonzero_dense r hr hx.1.2⟩,
      subset_closure hx.2⟩
  exact hE.of_subset_closure ha hb (fun _ hx↦⟨⟨hx.1.1,hx.1.2.1⟩,hx.2⟩) hD
end Box

variable {I J:Type} [Fintype I] [Fintype J] [DecidableEq I]
local notation "L" => (J→Circle)
local notation "D" => CircleProductModel J
local notation "F" => (J→ℝ)
local notation "W" => (I→Complex)
local notation "X" => (L×(F×W))
local notation "Dₓ" => (D×(F×W))
local notation "Iₓ" => 𝓘(ℝ,Dₓ)
local notation "Diffeo" => PartialDiffeomorph Iₓ Iₓ X X ∞
local notation "P₂" => StockTwoAxisParameters J
local instance angleAtlas : ChartedSpace D L := standardCircleProductChartedSpace J
local instance stockAtlas : ChartedSpace Dₓ X := prodChartedSpace D L (F×W) (F×W)

/-- True two-coordinate read, retaining the two actual complex
coordinates before the earlier joint squaring. -/
def actualStockTwoAxisPhysicalRead (i j:I) (h:j≠i) (l:L) (x:X) :
    TwoComplexParameters (P₂ i j h) :=
  ((actualStockTwoAxisRead i j h l x,x.2.2 j),x.2.2 i)

omit [Fintype I] in
theorem actualStockTwoAxisPhysicalRead_inverse (i j:I) (h:j≠i) (l:L) (x:X)
    (hx:x∈actualStockAxisReadingOpen l) :
    actualStockTwoAxisInsert i j h l (actualStockTwoAxisPhysicalRead i j h l x)=x := by
  refine Prod.ext ?_ ?_
  · exact (actualStockAxisAngleChart l).left_inv hx
  · refine Prod.ext rfl ?_
    funext k
    by_cases hi:k=i
    · subst k
      exact actualStockTwoAxisInsert_read_first i j h l _
    · by_cases hj:k=j
      · subst k
        exact actualStockTwoAxisInsert_read_second i j h l _
      · exact actualStockTwoAxisInsert_read_other i j h l _ hi hj

/-- The exact earlier two-squared-phase window applied to the
literal chart transition, including its original angular chart and
every point of the closed squared-radius box. -/
def ActualStockTwoSquaredPhaseWindow (δ:Diffeo) (i j:I) (h:j≠i) (l:L)
    (C:Set (P₂ i j h)) (r:ℝ) : Prop :=
  let K := actualStockTwoAxisInsert i j h l
  0<r ∧ twoComplexRadiusBox C r r⊆actualStockTwoAxisInput i j h l ∧
    MapsTo K (twoComplexRadiusBox C r r) δ.source ∧
    ActualTwoSquaredPhasesOn C r (fun u↦(δ (K u)).2.2 i) (fun u↦(δ (K u)).2.2 j)

/-- The literal previously constructed squared phases, evaluated on
the unchanged actual signed complex coordinate pair. -/
def actualStockTwoSquaredPhasesAt (δ:Diffeo) (i j:I) (h:j≠i) (l:L)
    (C:Set (P₂ i j h)) (r:ℝ) (x:X) : Complex×Complex :=
  let K := actualStockTwoAxisInsert i j h l
  let q := actualTwoSquaredRead (actualStockTwoAxisPhysicalRead i j h l x)
  (actualTwoSquaredPhase C r r (fun u↦(δ (K u)).2.2 i) q,
    actualSecondSquaredPhase C r r (fun u↦(δ (K u)).2.2 j) q)

/-- The earlier within-derivative squared phases and the now
globally assembled native phases are the same on the whole closed
box. Their values at both zero radii are not free choices. -/
theorem actualStockTwoSquaredPhases_identified (δ:Diffeo) (i j:I) (h:j≠i) (l:L)
    (C:Set (P₂ i j h)) (r:ℝ) (hW:ActualStockTwoSquaredPhaseWindow δ i j h l C r)
    (a b:X→Complex) (ha:ActualStockAxisPhaseOn δ i δ.source a) (hb:ActualStockAxisPhaseOn δ j δ.source b)
    (x:X) (hx:x∈actualStockAxisReadingOpen l)
    (hxC:actualStockTwoAxisPhysicalRead i j h l x∈twoComplexRadiusBox C r r) :
    actualStockTwoSquaredPhasesAt δ i j h l C r x=(a x,b x) := by
  let K := actualStockTwoAxisInsert i j h l
  let Q := twoComplexRadiusBox C r r
  let U := twoSquaredRadiusBox C r r
  let f := fun u:TwoComplexParameters (P₂ i j h)↦(δ (K u)).2.2 i
  let g := fun u:TwoComplexParameters (P₂ i j h)↦(δ (K u)).2.2 j
  let A := actualTwoSquaredPhase C r r f
  let B := actualSecondSquaredPhase C r r g
  let y := actualStockTwoAxisPhysicalRead i j h l x
  obtain ⟨hr,hIn,hSrc,hA,hB,_,hFact⟩ := hW
  have hK : ContinuousOn K Q := ((actualStockTwoAxisInsert_smoothOn i j h l).mono hIn).continuousOn
  have hS : MapsTo actualTwoSquaredRead Q U := actualTwoSquaredRead_mapsTo C r r
  have h1 := actualClosedTwoBox_first_factorUnique C r hr f (A∘actualTwoSquaredRead) (a∘K)
    (hA.continuousOn.comp (actualTwoSquaredRead_continuous (P₂ i j h)).continuousOn hS)
    (ha.1.continuousOn.comp hK hSrc)
    (fun u hu↦(hFact u hu).2.1) (fun u hu↦by
      have hh := (ha.2 (K u) (hSrc hu)).2
      change f u=(K u).2.2 i*(a∘K) u at hh
      rwa [actualStockTwoAxisInsert_read_first] at hh)
  have h2 := actualClosedTwoBox_second_factorUnique C r hr g (B∘actualTwoSquaredRead) (b∘K)
    (hB.continuousOn.comp (actualTwoSquaredRead_continuous (P₂ i j h)).continuousOn hS)
    (hb.1.continuousOn.comp hK hSrc)
    (fun u hu↦(hFact u hu).2.2) (fun u hu↦by
      have hh := (hb.2 (K u) (hSrc hu)).2
      change g u=(K u).2.2 j*(b∘K) u at hh
      rwa [actualStockTwoAxisInsert_read_second] at hh)
  have hKx : K y=x := actualStockTwoAxisPhysicalRead_inverse i j h l x hx
  have e1 : A (actualTwoSquaredRead y)=a (K y) := h1 hxC
  have e2 : B (actualTwoSquaredRead y)=b (K y) := h2 hxC
  rw [hKx] at e1 e2
  exact Prod.ext e1 e2

/-- The old two-squared-phase formula itself satisfies the
two-component cocycle where the three genuine boxed reads are
defined, with the middle box evaluated at the actual first
transition of the point. The boxes may use different angular
charts, different centers, and different radii. -/
theorem actualStockTwoSquaredPhases_cocycle_onThreeWindows
    (t₀₁ t₁₂ t₀₂:Diffeo) (i j:I) (h:j≠i) {U:Set X}
    (hi:ActualStockAxisTripleCocycleOn t₀₁ t₁₂ t₀₂ i U)
    (hj:ActualStockAxisTripleCocycleOn t₀₁ t₁₂ t₀₂ j U)
    (l₀₁ l₁₂ l₀₂:L) (C₀₁ C₁₂ C₀₂:Set (P₂ i j h)) (r₀₁ r₁₂ r₀₂:ℝ)
    (W₀₁:ActualStockTwoSquaredPhaseWindow t₀₁ i j h l₀₁ C₀₁ r₀₁)
    (W₁₂:ActualStockTwoSquaredPhaseWindow t₁₂ i j h l₁₂ C₁₂ r₁₂)
    (W₀₂:ActualStockTwoSquaredPhaseWindow t₀₂ i j h l₀₂ C₀₂ r₀₂)
    (x:X) (hx:x∈U)
    (hx₀₁:x∈actualStockAxisReadingOpen l₀₁) (hx₁₂:t₀₁ x∈actualStockAxisReadingOpen l₁₂)
    (hx₀₂:x∈actualStockAxisReadingOpen l₀₂)
    (hy₀₁:actualStockTwoAxisPhysicalRead i j h l₀₁ x∈twoComplexRadiusBox C₀₁ r₀₁ r₀₁)
    (hy₁₂:actualStockTwoAxisPhysicalRead i j h l₁₂ (t₀₁ x)∈twoComplexRadiusBox C₁₂ r₁₂ r₁₂)
    (hy₀₂:actualStockTwoAxisPhysicalRead i j h l₀₂ x∈twoComplexRadiusBox C₀₂ r₀₂ r₀₂) :
    let p₀₁ := actualStockTwoSquaredPhasesAt t₀₁ i j h l₀₁ C₀₁ r₀₁ x
    let p₁₂ := actualStockTwoSquaredPhasesAt t₁₂ i j h l₁₂ C₁₂ r₁₂ (t₀₁ x)
    let p₀₂ := actualStockTwoSquaredPhasesAt t₀₂ i j h l₀₂ C₀₂ r₀₂ x
    p₀₂=(p₁₂.1*p₀₁.1,p₁₂.2*p₀₁.2) := by
  obtain ⟨_,_,_,_,_,a₀₁,a₁₂,a₀₂,ha₀₁,ha₁₂,ha₀₂,haC⟩ := hi
  obtain ⟨_,_,_,_,_,b₀₁,b₁₂,b₀₂,hb₀₁,hb₁₂,hb₀₂,hbC⟩ := hj
  dsimp only
  rw [actualStockTwoSquaredPhases_identified t₀₁ i j h l₀₁ C₀₁ r₀₁ W₀₁ a₀₁ b₀₁ ha₀₁ hb₀₁ x hx₀₁ hy₀₁,
      actualStockTwoSquaredPhases_identified t₁₂ i j h l₁₂ C₁₂ r₁₂ W₁₂ a₁₂ b₁₂ ha₁₂ hb₁₂ (t₀₁ x) hx₁₂ hy₁₂,
      actualStockTwoSquaredPhases_identified t₀₂ i j h l₀₂ C₀₂ r₀₂ W₀₂ a₀₂ b₀₂ ha₀₂ hb₀₂ x hx₀₂ hy₀₂]
  exact Prod.ext (haC hx) (hbC hx)

#print axioms actualClosedTwoBox_first_factorUnique
#print axioms actualClosedTwoBox_second_factorUnique
#print axioms actualStockTwoAxisPhysicalRead_inverse
#print axioms actualStockTwoSquaredPhases_identified
#print axioms actualStockTwoSquaredPhases_cocycle_onThreeWindows
end CannasHarness.Chapter28ActualThreeBoxSquaredPhaseCocycle
