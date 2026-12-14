import CannasHarness.Chapter28ActualPhysicalCechTripleIntegralDefect

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 12500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function
open scoped ContDiff Topology
namespace CannasHarness.Chapter28ActualPhysicalCechApexContraction
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualPhysicalPotentialPeriodCalibration
open CannasHarness.Chapter28ActualIntegralPhysicalAffine
open CannasHarness.Chapter28ActualPhysicalCechTripleIntegralDefect

variable {ι N : Type} [Fintype N]
local notation "V" => (CircleProductModel N →L[ℝ] ℝ)
local notation "K" => IntegralPhysicalAffine N

/-- Affine defects are a genuine cocycle on any actually attained
quadruple, not on a formal simplex with no real common value.
Equality as functions eliminates both coefficients, not only the
period or only the scalar. -/
theorem actualPhysicalCechIntegralDefect_on_quad
    (P : Set V) (U : ι → Set V) (hP : Convex ℝ P) (hi : (interior P).Nonempty)
    (ho : ∀ i, IsOpen (U i)) (F : ι → ι → V → ℝ) (d : ι → ι → ι → K)
    (hd : ∀ i j k, EqOn (fun v ↦ F i j v + F j k v - F i k v)
      (actualIntegralAffineEval (d i j k)) (actualTriple P U i j k))
    (i j k l : ι) (hne : (actualQuad P U i j k l).Nonempty) :
    d j k l - d i k l + d i j l - d i j k = 0 := by
  apply actualIntegralAffine_eq_of_eqOn P (U i ∩ (U j ∩ (U k ∩ U l))) hP hi
    ((ho i).inter ((ho j).inter ((ho k).inter (ho l)))) hne
  intro x hx
  have h₁ := hd j k l (show x ∈ actualTriple P U j k l from ⟨hx.1,hx.2.2⟩)
  have h₂ := hd i k l (show x ∈ actualTriple P U i k l from ⟨hx.1,hx.2.1,hx.2.2.2⟩)
  have h₃ := hd i j l (show x ∈ actualTriple P U i j l from ⟨hx.1,hx.2.1,hx.2.2.1,hx.2.2.2.2⟩)
  have h₄ := hd i j k (show x ∈ actualTriple P U i j k from ⟨hx.1,hx.2.1,hx.2.2.1,hx.2.2.2.1⟩)
  rw [actualIntegralAffineEval_sub,actualIntegralAffineEval_add,actualIntegralAffineEval_sub,
    actualIntegralAffineEval_zero,←h₁,←h₂,←h₃,←h₄]
  ring

/-- A single apex window serving every attained triple gives a
computable contraction. Only the quadruple consisting of the
actual triple and this known apex is used. -/
def ActualPhysicalCechHasApex (P : Set V) (U : ι → Set V) (b : ι) : Prop :=
  ∀ i j k, (actualTriple P U i j k).Nonempty → (actualQuad P U b i j k).Nonempty

omit [Fintype N] in
/-- A concrete value contraction is sufficient: it stays in
every window that contains its input and enters the chosen apex.
There is no inference of such a map from mere convexity of P. -/
theorem actualPhysicalCechHasApex_of_valueContraction
    (P : Set V) (U : ι → Set V) (b : ι) (σ : V → V)
    (hs : MapsTo σ P (P ∩ U b))
    (hw : ∀ i, MapsTo σ (P ∩ U i) (U i)) :
    ActualPhysicalCechHasApex P U b := by
  rintro i j k ⟨x,hx⟩
  exact ⟨σ x,(hs hx.1).1,(hs hx.1).2,
    hw i ⟨hx.1,hx.2.1⟩,hw j ⟨hx.1,hx.2.2.1⟩,hw k ⟨hx.1,hx.2.2.2⟩⟩

/-- An explicit computable apex case. Half-scaling preserves the
convex range and each convex parent containing the common physical
origin. An apex containing the three-quarter ball receives every
attained value, even if it does not itself cover the entire range. -/
theorem actualPhysicalCechHasApex_of_halfScaling
    (P : Set V) (U : ι → Set V) (b : ι) (R : ℝ) (hR : 0 < R)
    (hP : Convex ℝ P) (hP₀ : (0:V) ∈ P) (hBound : ∀ v ∈ P, ‖v‖ ≤ R)
    (hu : ∀ i, Convex ℝ (U i)) (hu₀ : ∀ i, (0:V) ∈ U i)
    (hb : Metric.ball (0:V) (3*R/4) ⊆ U b) :
    ActualPhysicalCechHasApex P U b := by
  let σ : V → V := fun v ↦ (1/2:ℝ) • v
  have halfMem (Q : Set V) (hQ : Convex ℝ Q) (h₀ : (0:V) ∈ Q) {v : V} (hv : v ∈ Q) :
      σ v ∈ Q := by
    have h : (1/2:ℝ) • (0:V) + (1/2:ℝ) • v ∈ Q :=
      hQ h₀ hv (by norm_num) (by norm_num) (by norm_num)
    simpa only [σ,smul_zero,zero_add] using h
  apply actualPhysicalCechHasApex_of_valueContraction P U b σ
  · intro v hv
    refine ⟨halfMem P hP hP₀ hv,hb ?_⟩
    rw [Metric.mem_ball,dist_zero_right]
    change ‖(1/2:ℝ) • v‖ < 3*R/4
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
    linarith only [hR,hBound v hv]
  · exact fun i _ hv ↦ halfMem (U i) (hu i) (hu₀ i) hv.2

/-- The unwrapped scalar cocycle, exactly on the real triple
rather than only modulo phase or affine functions. -/
structure ActualAdditivePhysicalCech (P : Set V) (U : ι → Set V) where
  scalar : ι → ι → V → ℝ
  smooth : ∀ i j, ContDiffOn ℝ ∞ (scalar i j) (actualPair P U i j)
  add_cocycle : ∀ i j k, ∀ v ∈ actualTriple P U i j k, scalar i j v + scalar j k v = scalar i k v

/-- A finite or infinite star of attained intersections has this
explicit normalization. The lattice and scalar coboundaries
are separate consequences of the same affine equality. -/
structure ActualConedPhysicalCechNormalization
    (P : Set V) (U : ι → Set V) (F : ActualPhysicalOrderedCechPotentials P U) (b : ι) where
  defect : ι → ι → ι → K
  edge : ι → ι → K
  edge_at_apex : ∀ i j, edge i j = defect b i j
  true_defect : ∀ i j k, EqOn (fun v ↦ F.scalar i j v + F.scalar j k v - F.scalar i k v)
    (actualIntegralAffineEval (defect i j k)) (actualTriple P U i j k)
  lattice_coboundary : ∀ i j k, (actualTriple P U i j k).Nonempty →
    (edge i j).1 + (edge j k).1 - (edge i k).1 = (defect i j k).1
  scalar_coboundary : ∀ i j k, (actualTriple P U i j k).Nonempty →
    (edge i j).2 + (edge j k).2 - (edge i k).2 = (defect i j k).2
  normalized : ActualAdditivePhysicalCech P U
  subtracts : ∀ i j v, normalized.scalar i j v = F.scalar i j v - actualIntegralAffineEval (edge i j) v
  phases_same : ∀ i j, EqOn
    (actualPhysicalPotentialPhase (actualPair P U i j) (normalized.scalar i j) 1)
    (actualPhysicalPotentialPhase (actualPair P U i j) (F.scalar i j) 1) (actualPair P U i j)

/-- Subtract the exact edge affine coefficient d(b,i,j), which
is computed from the same original period data. The modified
real potentials retain the genuine phases everywhere and now
satisfy exact scalar addition on every actual triple. -/
theorem exists_actualConedPhysicalCechNormalization
    (P : Set V) (U : ι → Set V) (hP : Convex ℝ P) (hi : (interior P).Nonempty)
    (ho : ∀ i, IsOpen (U i)) (hc : ∀ i, Convex ℝ (U i))
    (F : ActualPhysicalOrderedCechPotentials P U) (b : ι)
    (hA : ActualPhysicalCechHasApex P U b) :
    Nonempty (ActualConedPhysicalCechNormalization P U F b) := by
  obtain ⟨d,hd⟩ := exists_actualPhysicalCechIntegralDefects P U hP hi ho hc F
  let a : ι → ι → K := fun i j ↦ d b i j
  let G : ι → ι → V → ℝ := fun i j v ↦ F.scalar i j v - actualIntegralAffineEval (a i j) v
  have ha (i j k : ι) (hne : (actualTriple P U i j k).Nonempty) : a i j + a j k - a i k = d i j k := by
    have h := actualPhysicalCechIntegralDefect_on_quad P U hP hi ho F.scalar d hd b i j k (hA i j k hne)
    change d b i j + d b j k - d b i k = d i j k
    calc
      _ = d i j k - (d i j k - d b j k + d b i k - d b i j) := by abel
      _ = _ := by rw [h,sub_zero]
  have hSmooth (i j : ι) : ContDiffOn ℝ ∞ (G i j) (actualPair P U i j) :=
    (F.smooth i j).sub (actualIntegralAffineEval_smooth (a i j)).contDiffOn
  have hAdd (i j k : ι) (v : V) (hv : v ∈ actualTriple P U i j k) :
      G i j v + G j k v = G i k v := by
    have hCoeff := congrArg (fun r : K ↦ actualIntegralAffineEval r v) (ha i j k ⟨v,hv⟩)
    rw [actualIntegralAffineEval_sub,actualIntegralAffineEval_add,←hd i j k hv] at hCoeff
    dsimp only [G]
    linarith only [hCoeff]
  refine ⟨⟨d,a,fun _ _ ↦ rfl,hd,?_,?_,⟨G,hSmooth,hAdd⟩,fun _ _ _ ↦ rfl,?_⟩⟩
  · intro i j k h
    exact congrArg Prod.fst (ha i j k h)
  · intro i j k h
    exact congrArg Prod.snd (ha i j k h)
  · intro i j v hv
    exact actualIntegralAffine_sub_preservesPhase _ _ _ v
      (((uniqueDiffOn_convex hP hi).inter ((ho i).inter (ho j))) v hv)
      ((F.smooth i j).differentiableOn (by simp) v hv)

#print axioms actualPhysicalCechIntegralDefect_on_quad
#print axioms actualPhysicalCechHasApex_of_valueContraction
#print axioms actualPhysicalCechHasApex_of_halfScaling
#print axioms exists_actualConedPhysicalCechNormalization
end CannasHarness.Chapter28ActualPhysicalCechApexContraction
