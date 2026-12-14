import CannasHarness.HW23ActualBorelVerticalNormalization

/-! HW23(2c), footnote 20: vary the genuine base along a common clock inside
one original chart, contract only the actual model fiber, and compare normalized
cochain values of any two actual lifted edges. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 410000

noncomputable section
open Set Function Topology Bundle
open scoped unitInterval

namespace CannasHarness.Smooth.HW23ActualBorelLiftChoiceOnChart

open CannasHarness.Smooth.HW23ActualBorelRelativeEdge
open CannasHarness.Smooth.HW23ActualSingularSignedSquare
open CannasHarness.Ch17ActualKodairaThurston

variable {B F Z : Type*} [TopologicalSpace B] [TopologicalSpace F] [TopologicalSpace Z]
  {p : Z → B}

/-- The true local center lift for the specified, potentially nonconstant, base clock. -/
def movingFiberCenterPath (T : Trivialization F p) (f₀ : F) (base : C(I,B))
    (hbase : ∀ t, base t ∈ T.baseSet) : C(I,Z) :=
  ⟨T.toOpenPartialHomeomorph.symm ∘ fun t ↦ (base t,f₀),
    T.continuousOn_invFun.comp_continuous (base.continuous.prodMk continuous_const)
      (fun t ↦ T.mem_target.mpr (hbase t))⟩

/-- Actual varying-base square: only the model fiber coordinate is contracted;
the original base(x) is unchanged at every (x,y). -/
def movingFiberContractionSquare (T : Trivialization F p) (D : C(I × F,F))
    (base : C(I,B)) (hbase : ∀ t, base t ∈ T.baseSet)
    (γ : C(I,Z)) (hγ : ∀ t, p (γ t) = base t) : C(I × I,Z) := by
  have hg (t : I) : γ t ∈ T.source := T.mem_source.mpr ((hγ t).symm ▸ hbase t)
  have hTγ : Continuous (T ∘ γ) := T.continuousOn_toFun.comp_continuous γ.continuous hg
  let K : I × I → B × F := fun z ↦ (base z.1,D (z.2,(T (γ z.1)).2))
  have hK : Continuous K := (base.continuous.comp continuous_fst).prodMk
    (D.continuous.comp (continuous_snd.prodMk (hTγ.snd.comp continuous_fst)))
  exact ⟨T.toOpenPartialHomeomorph.symm ∘ K,
    T.continuousOn_invFun.comp_continuous hK (fun z ↦ T.mem_target.mpr (hbase z.1))⟩

theorem movingFiberContractionSquare_projection (T : Trivialization F p) (D : C(I × F,F))
    (base : C(I,B)) (hbase : ∀ t, base t ∈ T.baseSet)
    (γ : C(I,Z)) (hγ : ∀ t, p (γ t) = base t) (z : I × I) :
    p (movingFiberContractionSquare T D base hbase γ hγ z) = base z.1 :=
  T.proj_symm_apply (T.mem_target.mpr (hbase z.1))

theorem movingFiberContractionSquare_bottom (T : Trivialization F p) (D : C(I × F,F))
    (h₀ : ∀ v, D (0,v) = v) (base : C(I,B)) (hbase : ∀ t, base t ∈ T.baseSet)
    (γ : C(I,Z)) (hγ : ∀ t, p (γ t) = base t) (t : I) :
    movingFiberContractionSquare T D base hbase γ hγ (t,0) = γ t := by
  have hs : γ t ∈ T.source := T.mem_source.mpr ((hγ t).symm ▸ hbase t)
  change T.toOpenPartialHomeomorph.symm (base t,D (0,(T (γ t)).2)) = γ t
  rw [h₀,show (base t,(T (γ t)).2) = T (γ t) from Prod.ext ((T.coe_fst hs).trans (hγ t)).symm rfl]
  exact T.toOpenPartialHomeomorph.left_inv hs

theorem movingFiberContractionSquare_top (T : Trivialization F p) (D : C(I × F,F))
    (f₀ : F) (h₁ : ∀ v, D (1,v) = f₀) (base : C(I,B)) (hbase : ∀ t, base t ∈ T.baseSet)
    (γ : C(I,Z)) (hγ : ∀ t, p (γ t) = base t) (t : I) :
    movingFiberContractionSquare T D base hbase γ hγ (t,1) =
      movingFiberCenterPath T f₀ base hbase t := by
  change T.toOpenPartialHomeomorph.symm (base t,D (1,(T (γ t)).2)) =
    T.toOpenPartialHomeomorph.symm (base t,f₀)
  rw [h₁]

/-- Native cochain values agree with the common center lift, because the entire
side edges are vertical and the actual signed square boundary annihilates c. -/
theorem movingFiberContraction_edgeValue_center (T : Trivialization F p) (D : C(I × F,F))
    (f₀ : F) (h₀ : ∀ v, D (0,v) = v) (h₁ : ∀ v, D (1,v) = f₀)
    (base : C(I,B)) (hbase : ∀ t, base t ∈ T.baseSet) (γ : C(I,Z)) (hγ : ∀ t, p (γ t) = base t)
    {K : Type*} [AddCommGroup K] (c : ActualEdgeCochain Z K) (hc : actualEdgeCocycle c)
    (hv : ∀ (e : KTSingularSimplex Z 1) (b : B), (∀ s, p (e s) = b) → c e = 0) :
    c (γ.comp ktSingularEdgeClock) = c ((movingFiberCenterPath T f₀ base hbase).comp ktSingularEdgeClock) := by
  let Q := movingFiberContractionSquare T D base hbase γ hγ
  have hB : signedSquareBottom Q = γ.comp ktSingularEdgeClock := by
    ext s
    rw [signedSquareBottom_eval]
    exact movingFiberContractionSquare_bottom T D h₀ base hbase γ hγ (ktSingularEdgeClock s)
  have hT : signedSquareTop Q = (movingFiberCenterPath T f₀ base hbase).comp ktSingularEdgeClock := by
    ext s
    rw [signedSquareTop_eval]
    exact movingFiberContractionSquare_top T D f₀ h₁ base hbase γ hγ (ktSingularEdgeClock s)
  have hR : c (signedSquareRight Q) = 0 := by
    apply hv (signedSquareRight Q) (base 1)
    intro s
    rw [signedSquareRight_eval]
    exact movingFiberContractionSquare_projection T D base hbase γ hγ (1,ktSingularEdgeClock s)
  have hL : c (signedSquareLeft Q) = 0 := by
    apply hv (signedSquareLeft Q) (base 0)
    intro s
    rw [signedSquareLeft_eval]
    exact movingFiberContractionSquare_projection T D base hbase γ hγ (0,ktSingularEdgeClock s)
  have h := actualSignedSquare_cocycle Q c ((actualEdgeCocycle_iff_actual_boundary c).mp hc)
  rw [hB,hT,hR,hL,add_zero,sub_zero] at h
  exact sub_eq_zero.mp h

theorem movingFiberContraction_edgeValue_eq (T : Trivialization F p) (D : C(I × F,F))
    (f₀ : F) (h₀ : ∀ v, D (0,v) = v) (h₁ : ∀ v, D (1,v) = f₀)
    (base : C(I,B)) (hbase : ∀ t, base t ∈ T.baseSet) (γ η : C(I,Z))
    (hγ : ∀ t, p (γ t) = base t) (hη : ∀ t, p (η t) = base t)
    {K : Type*} [AddCommGroup K] (c : ActualEdgeCochain Z K) (hc : actualEdgeCocycle c)
    (hv : ∀ (e : KTSingularSimplex Z 1) (b : B), (∀ s, p (e s) = b) → c e = 0) :
    c (γ.comp ktSingularEdgeClock) = c (η.comp ktSingularEdgeClock) :=
  (movingFiberContraction_edgeValue_center T D f₀ h₀ h₁ base hbase γ hγ c hc hv).trans
    (movingFiberContraction_edgeValue_center T D f₀ h₀ h₁ base hbase η hη c hc hv).symm

#print axioms movingFiberContractionSquare_projection
#print axioms movingFiberContractionSquare_bottom
#print axioms movingFiberContractionSquare_top
#print axioms movingFiberContraction_edgeValue_center
#print axioms movingFiberContraction_edgeValue_eq
end CannasHarness.Smooth.HW23ActualBorelLiftChoiceOnChart
