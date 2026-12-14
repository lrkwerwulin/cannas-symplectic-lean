import CannasHarness.HW23ActualBorelLiftedTriangleSquare
import CannasHarness.HW23ActualBorelRelativeEdge

/-! HW23(2c), footnote 20: a literal contraction of the model fiber produces
a genuine relative 0-cochain correction. Subtracting the already verified
signed coboundary makes the cochain vanish on all actual vertical edges. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 470000

noncomputable section
open Set Function Topology Bundle
open scoped unitInterval

namespace CannasHarness.Smooth.HW23ActualBorelVerticalNormalization

open CannasHarness.Smooth.HW23ActualLocalBorel
open CannasHarness.Smooth.HW23ActualStockBorelBundle
open CannasHarness.Smooth.HW23ActualBorelRelativeEdge
open CannasHarness.Smooth.HW23ActualSingularSignedSquare
open CannasHarness.Ch17ActualKodairaThurston

section OneChart

variable {B F Z : Type*} [TopologicalSpace B] [TopologicalSpace F] [TopologicalSpace Z]
  {p : Z → B}

/-- The point of this literal fiber with model coordinate f₀ in the actual chart. -/
def chartFiberContractionCenter (T : Trivialization F p) (b : B) (hb : b ∈ T.baseSet)
    (f₀ : F) : {q : Z // p q = b} :=
  ⟨T.toOpenPartialHomeomorph.symm (b,f₀),T.proj_symm_apply (T.mem_target.mpr hb)⟩

/-- The given continuous contraction induces a genuinely continuous map on
the entire actual inverse-image fiber, varying both clock and fiber point. -/
def chartFiberTrueContraction (T : Trivialization F p) (D : C(I × F,F))
    (b : B) (hb : b ∈ T.baseSet) :
    C(I × {q : Z // p q = b},{q : Z // p q = b}) := by
  let Q := {q : Z // p q = b}
  have hq (z : I × Q) : z.2.val ∈ T.source := T.mem_source.mpr (z.2.property.symm ▸ hb)
  have hT : Continuous (fun z : I × Q ↦ T z.2.val) :=
    T.continuousOn_toFun.comp_continuous (continuous_subtype_val.comp continuous_snd) hq
  let K : I × Q → B × F := fun z ↦ (b,D (z.1,(T z.2.val).2))
  have hK : Continuous K := continuous_const.prodMk (D.continuous.comp (continuous_fst.prodMk hT.snd))
  have hM : Continuous (T.toOpenPartialHomeomorph.symm ∘ K) :=
    T.continuousOn_invFun.comp_continuous hK (fun _ ↦ T.mem_target.mpr hb)
  exact ⟨fun z ↦ ⟨T.toOpenPartialHomeomorph.symm (K z),T.proj_symm_apply (T.mem_target.mpr hb)⟩,
    hM.subtype_mk _⟩

theorem chartFiberTrueContraction_endpoints (T : Trivialization F p) (D : C(I × F,F))
    (f₀ : F) (h₀ : ∀ v, D (0,v) = v) (h₁ : ∀ v, D (1,v) = f₀)
    (b : B) (hb : b ∈ T.baseSet) :
    (∀ q : {q : Z // p q = b}, chartFiberTrueContraction T D b hb (0,q) = q) ∧
    ∀ q : {q : Z // p q = b},
      chartFiberTrueContraction T D b hb (1,q) = chartFiberContractionCenter T b hb f₀ := by
  constructor
  · intro q
    apply Subtype.ext
    change T.toOpenPartialHomeomorph.symm (b,D (0,(T q.val).2)) = q.val
    rw [h₀]
    have hs : q.val ∈ T.source := T.mem_source.mpr (q.property.symm ▸ hb)
    rw [show (b,(T q.val).2) = T q.val from Prod.ext ((T.coe_fst hs).trans q.property).symm rfl]
    exact T.toOpenPartialHomeomorph.left_inv hs
  · intro q
    apply Subtype.ext
    change T.toOpenPartialHomeomorph.symm (b,D (1,(T q.val).2)) =
      T.toOpenPartialHomeomorph.symm (b,f₀)
    rw [h₁]

/-- Contract the actual fiber coordinate of q in a genuine chart. The base b is
constant throughout this native path; continuity needs only b in its chart. -/
def chartFiberContractionPath (T : Trivialization F p) (D : C(I × F,F))
    (b : B) (hb : b ∈ T.baseSet) (q : Z) : C(I,Z) := by
  let K : I → B × F := fun t ↦ (b,D (t,(T q).2))
  have hK : Continuous K := continuous_const.prodMk
    (D.continuous.comp (continuous_id.prodMk continuous_const))
  exact ⟨T.toOpenPartialHomeomorph.symm ∘ K,
    T.continuousOn_invFun.comp_continuous hK (fun _ ↦ T.mem_target.mpr hb)⟩

/-- The tracked path of each actual fiber point is precisely the true fiber
contraction at that same point and clock. -/
theorem chartFiberContractionPath_is_trueMap (T : Trivialization F p) (D : C(I × F,F))
    (b : B) (hb : b ∈ T.baseSet) (q : {q : Z // p q = b}) (t : I) :
    (chartFiberTrueContraction T D b hb (t,q)).val = chartFiberContractionPath T D b hb q.val t :=
  rfl

def chartFiberContractionEdge (T : Trivialization F p) (D : C(I × F,F))
    (b : B) (hb : b ∈ T.baseSet) (q : Z) : KTSingularSimplex Z 1 :=
  (chartFiberContractionPath T D b hb q).comp ktSingularEdgeClock

theorem chartFiberContractionEdge_projects (T : Trivialization F p) (D : C(I × F,F))
    (b : B) (hb : b ∈ T.baseSet) (q : Z) (s : KTSingularDelta 1) :
    p (chartFiberContractionEdge T D b hb q s) = b :=
  T.proj_symm_apply (T.mem_target.mpr hb)

/-- Contract all points of the same vertical edge simultaneously in its genuine
chart; the resulting continuous square still has constant base b. -/
def chartFiberContractionSquare (T : Trivialization F p) (D : C(I × F,F))
    (b : B) (hb : b ∈ T.baseSet) (e : KTSingularSimplex Z 1)
    (he : ∀ s, p (e s) = b) : C(I × I,Z) := by
  let γ := ktSingularEdgePath e
  have hs (t : I) : γ t ∈ T.source := T.mem_source.mpr
    ((he (ktSingularEdgeParam t)).symm ▸ hb)
  have hTγ : Continuous (T ∘ γ.toContinuousMap) :=
    T.continuousOn_toFun.comp_continuous γ.continuous hs
  let K : I × I → B × F := fun z ↦ (b,D (z.2,(T (γ z.1)).2))
  have hK : Continuous K := continuous_const.prodMk
    (D.continuous.comp (continuous_snd.prodMk (hTγ.snd.comp continuous_fst)))
  exact ⟨T.toOpenPartialHomeomorph.symm ∘ K,
    T.continuousOn_invFun.comp_continuous hK (fun _ ↦ T.mem_target.mpr hb)⟩

theorem chartFiberContractionSquare_edges (T : Trivialization F p) (D : C(I × F,F))
    (f₀ : F) (h₀ : ∀ v, D (0,v) = v) (h₁ : ∀ v, D (1,v) = f₀)
    (b : B) (hb : b ∈ T.baseSet) (e : KTSingularSimplex Z 1)
    (he : ∀ s, p (e s) = b) :
    let Q := chartFiberContractionSquare T D b hb e he
    signedSquareBottom Q = e ∧
    signedSquareRight Q = chartFiberContractionEdge T D b hb (e (ktSingularVertex 1 1)) ∧
    signedSquareTop Q = ktSingularConstant 1 (T.toOpenPartialHomeomorph.symm (b,f₀)) ∧
    signedSquareLeft Q = chartFiberContractionEdge T D b hb (e (ktSingularVertex 1 0)) := by
  let γ := ktSingularEdgePath e
  refine ⟨ContinuousMap.ext (fun s ↦ ?_),ContinuousMap.ext (fun s ↦ ?_),
    ContinuousMap.ext (fun s ↦ ?_),ContinuousMap.ext (fun s ↦ ?_)⟩
  · rw [signedSquareBottom_eval]
    change T.toOpenPartialHomeomorph.symm
      (b,D (0,(T (γ (ktSingularEdgeClock s))).2)) = e s
    rw [h₀]
    have hp : p (γ (ktSingularEdgeClock s)) = b :=
      he (ktSingularEdgeParam (ktSingularEdgeClock s))
    have hsource : γ (ktSingularEdgeClock s) ∈ T.source := T.mem_source.mpr (hp.symm ▸ hb)
    have hpair : (b,(T (γ (ktSingularEdgeClock s))).2) = T (γ (ktSingularEdgeClock s)) :=
      Prod.ext ((T.coe_fst hsource).trans hp).symm rfl
    rw [hpair]
    exact (T.toOpenPartialHomeomorph.left_inv hsource).trans
      (congrArg (fun f : KTSingularSimplex Z 1 ↦ f s) (ktSingularPathEdge_edgePath e))
  · rw [signedSquareRight_eval]
    change T.toOpenPartialHomeomorph.symm
      (b,D (ktSingularEdgeClock s,(T (γ 1)).2)) =
        T.toOpenPartialHomeomorph.symm (b,D (ktSingularEdgeClock s,(T (e (ktSingularVertex 1 1))).2))
    rw [γ.target]
  · rw [signedSquareTop_eval]
    change T.toOpenPartialHomeomorph.symm
      (b,D (1,(T (γ (ktSingularEdgeClock s))).2)) = T.toOpenPartialHomeomorph.symm (b,f₀)
    rw [h₁]
  · rw [signedSquareLeft_eval]
    change T.toOpenPartialHomeomorph.symm
      (b,D (ktSingularEdgeClock s,(T (γ 0)).2)) =
        T.toOpenPartialHomeomorph.symm (b,D (ktSingularEdgeClock s,(T (e (ktSingularVertex 1 0))).2))
    rw [γ.source]

/-- The actual signed square determines the value of any vertical edge as the
difference of its actual endpoint-contraction edge values. -/
theorem chartFiberContraction_signed_edge
    (T : Trivialization F p) (D : C(I × F,F))
    (f₀ : F) (h₀ : ∀ v, D (0,v) = v) (h₁ : ∀ v, D (1,v) = f₀)
    (b : B) (hb : b ∈ T.baseSet) (e : KTSingularSimplex Z 1) (he : ∀ s, p (e s) = b)
    {K : Type*} [AddCommGroup K] (c : KTSingularSimplex Z 1 → K)
    (hc : (FreeAbelianGroup.lift c).comp (ktSingularBoundaryTwo Z) = 0) :
    c e = c (chartFiberContractionEdge T D b hb (e (ktSingularVertex 1 0))) -
      c (chartFiberContractionEdge T D b hb (e (ktSingularVertex 1 1))) := by
  let Q := chartFiberContractionSquare T D b hb e he
  obtain ⟨hB,hR,hT,hL⟩ := chartFiberContractionSquare_edges T D f₀ h₀ h₁ b hb e he
  have hC := actualSignedSquare_cocycle Q c hc
  have hconstant : c (ktSingularConstant 1 (T.toOpenPartialHomeomorph.symm (b,f₀))) = 0 :=
    actualEdgeCocycle_constant c ((actualEdgeCocycle_iff_actual_boundary c).mpr hc) _
  rw [hB,hR,hT,hL,hconstant,sub_zero] at hC
  exact eq_sub_iff_add_eq.mpr (sub_eq_zero.mp hC)

end OneChart

section Actual

variable (G P E : Type*) [AddGroup G] [AddAction G P] [AddAction G E]
  [TopologicalSpace P] [TopologicalSpace E] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [ContinuousVAdd G P] [ContinuousVAdd G E] {ι : Type*}
  (opens : ι → Set (OrbitSpace G P)) (charts : ∀ i, PrincipalOpenCoordinates G P (opens i))
  (covers : ∀ b, ∃ i, b ∈ opens i)
  (D : C(I × E,E)) (e₀ : E) (h₀ : ∀ v, D (0,v) = v) (h₁ : ∀ v, D (1,v) = e₀)
  {K : Type*} [AddCommGroup K]

include opens charts covers D e₀ h₀ h₁ in
/-- One setwise chart choice per base point suffices. The genuine relative
primitive is the negative of the actual endpoint-contraction edge value.
No continuity of the chart choice or of the point cochain is required. -/
theorem actualBorelVerticalContraction_relativePrimitive
    (A : Set (OrbitSpace G P)) (c : ActualEdgeCochain (BorelSpace G P E) K)
    (hc : actualEdgeCocycle c)
    (hrel : ∀ e : KTSingularSimplex (BorelSpace G P E) 1,
      (∀ s, borelProjection G P E (e s) ∈ A) → c e = 0) :
    ∃ u : BorelSpace G P E → K, (∀ q, borelProjection G P E q ∈ A → u q = 0) ∧
      ∀ (e : KTSingularSimplex (BorelSpace G P E) 1) (b : OrbitSpace G P),
        (∀ s, borelProjection G P E (e s) = b) → c e = actualEdgeCoboundary u e := by
  classical
  choose i hi using covers
  let T (b : OrbitSpace G P) := actualBorelTrivialization G P E (charts (i b))
  have hT (b : OrbitSpace G P) : b ∈ (T b).baseSet := hi b
  let u (q : BorelSpace G P E) :=
    -c (chartFiberContractionEdge (T (borelProjection G P E q)) D
      (borelProjection G P E q) (hT (borelProjection G P E q)) q)
  refine ⟨u,?_,?_⟩
  · intro q hq
    apply neg_eq_zero.mpr
    apply hrel
    intro s
    have hp := chartFiberContractionEdge_projects (T (borelProjection G P E q)) D
      (borelProjection G P E q) (hT (borelProjection G P E q)) q s
    rw [hp]
    exact hq
  · intro e b he
    have hE := chartFiberContraction_signed_edge (T b) D e₀ h₀ h₁ b (hT b) e he c
      ((actualEdgeCocycle_iff_actual_boundary c).mp hc)
    have hu (q : BorelSpace G P E) (hq : borelProjection G P E q = b) :
        u q = -c (chartFiberContractionEdge (T b) D b (hT b) q) := by
      change -c (chartFiberContractionEdge (T (borelProjection G P E q)) D
        (borelProjection G P E q) (hT (borelProjection G P E q)) q) = _
      rw [hq]
    rw [actualEdgeCoboundary,hu _ (he (ktSingularVertex 1 1)),hu _ (he (ktSingularVertex 1 0))]
    rw [hE]
    abel

/-- The pre-existing native signed coboundary is closed by the pre-existing
dual boundary identities, not a new or independent sign convention. -/
theorem actualNativeEdgeCoboundary_isClosed {X K' : Type*}
    [TopologicalSpace X] [AddCommGroup K'] (u : X → K') :
    actualEdgeCocycle (actualEdgeCoboundary u) := by
  apply (actualEdgeCocycle_iff_actual_boundary _).mpr
  rw [actualEdgeCoboundary_actual_boundary,AddMonoidHom.comp_assoc,ktSingularBoundaryOne_comp_two]
  exact AddMonoidHom.comp_zero _

include opens charts covers D e₀ h₀ h₁ in
/-- Subtract the exact genuine signed coboundary. The new cochain is closed,
relative on the same inverse-image subspace, and zero on all true vertical edges. -/
theorem actualBorelVerticalContraction_relativeNormalize
    (A : Set (OrbitSpace G P)) (c : ActualEdgeCochain (BorelSpace G P E) K)
    (hc : actualEdgeCocycle c)
    (hrel : ∀ e : KTSingularSimplex (BorelSpace G P E) 1,
      (∀ s, borelProjection G P E (e s) ∈ A) → c e = 0) :
    ∃ u : BorelSpace G P E → K, (∀ q, borelProjection G P E q ∈ A → u q = 0) ∧
      let c' := c - actualEdgeCoboundary u
      actualEdgeCocycle c' ∧
      (∀ e : KTSingularSimplex (BorelSpace G P E) 1,
        (∀ s, borelProjection G P E (e s) ∈ A) → c' e = 0) ∧
      ∀ (e : KTSingularSimplex (BorelSpace G P E) 1) (b : OrbitSpace G P),
        (∀ s, borelProjection G P E (e s) = b) → c' e = 0 := by
  obtain ⟨u,hu,he⟩ :=
    actualBorelVerticalContraction_relativePrimitive G P E opens charts covers D e₀ h₀ h₁ A c hc hrel
  let v := actualEdgeCoboundary u
  have hv := actualNativeEdgeCoboundary_isClosed u
  refine ⟨u,hu,?_,?_,?_⟩
  · intro T
    change (c (ktSingularFace T 0) - v (ktSingularFace T 0)) -
      (c (ktSingularFace T 1) - v (ktSingularFace T 1)) +
      (c (ktSingularFace T 2) - v (ktSingularFace T 2)) = 0
    calc
      _ = (c (ktSingularFace T 0) - c (ktSingularFace T 1) + c (ktSingularFace T 2)) -
          (v (ktSingularFace T 0) - v (ktSingularFace T 1) + v (ktSingularFace T 2)) := by abel
      _ = 0 := by rw [hc T,hv T,sub_zero]
  · intro e he'
    change c e - (u (e (ktSingularVertex 1 1)) - u (e (ktSingularVertex 1 0))) = 0
    simp only [hrel e he',hu (e (ktSingularVertex 1 1)) (he' (ktSingularVertex 1 1)),
      hu (e (ktSingularVertex 1 0)) (he' (ktSingularVertex 1 0)),sub_zero]
  · intro e b hV
    change c e - actualEdgeCoboundary u e = 0
    rw [he e b hV,sub_self]

end Actual

#print axioms chartFiberTrueContraction
#print axioms chartFiberTrueContraction_endpoints
#print axioms chartFiberContractionPath_is_trueMap
#print axioms chartFiberContractionEdge_projects
#print axioms chartFiberContractionSquare_edges
#print axioms chartFiberContraction_signed_edge
#print axioms actualBorelVerticalContraction_relativePrimitive
#print axioms actualNativeEdgeCoboundary_isClosed
#print axioms actualBorelVerticalContraction_relativeNormalize
end CannasHarness.Smooth.HW23ActualBorelVerticalNormalization
