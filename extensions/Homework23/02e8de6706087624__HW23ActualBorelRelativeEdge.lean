import CannasHarness.HW23ActualBorelGivenPathLift
import CannasHarness.Chapter17ActualKodairaThurstonSingularConcatTriangle

/-! HW23(2c), footnote 20: actual degree-one relative coboundary reflection for
the genuine Borel projection. Edges and triangles are the literal continuous
standard simplices and use the original signed boundary. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

noncomputable section
open Set Function Topology Bundle
open scoped unitInterval

namespace CannasHarness.Smooth.HW23ActualBorelRelativeEdge

open CannasHarness.Smooth.HW23ActualLocalBorel
open CannasHarness.Smooth.HW23ActualStockBorelBundle
open CannasHarness.Smooth.HW23ActualBorelGivenPathLift
open CannasHarness.Ch17ActualKodairaThurston

section LiteralCochains

variable {X Y K : Type*} [TopologicalSpace X] [TopologicalSpace Y] [AddCommGroup K]

/-- A degree-one cochain specified on the genuine free singular-chain generators. -/
abbrev ActualEdgeCochain (X K : Type*) [TopologicalSpace X] := KTSingularSimplex X 1 → K

def actualEdgeLinear (c : ActualEdgeCochain X K) : KTSingularChain X 1 →+ K :=
  FreeAbelianGroup.lift c

def actualEdgeCocycle (c : ActualEdgeCochain X K) : Prop :=
  ∀ T : KTSingularSimplex X 2,
    c (ktSingularFace T 0) - c (ktSingularFace T 1) + c (ktSingularFace T 2) = 0

/-- The triangle equality is exactly vanishing on the native signed singular boundary. -/
theorem actualEdgeCocycle_iff_actual_boundary (c : ActualEdgeCochain X K) :
    actualEdgeCocycle c ↔ (actualEdgeLinear c).comp (ktSingularBoundaryTwo X) = 0 := by
  constructor
  · intro h
    apply FreeAbelianGroup.lift_ext
    intro T
    rw [AddMonoidHom.comp_apply,ktSingularBoundaryTwo_generator,map_add,map_sub]
    simpa only [actualEdgeLinear,FreeAbelianGroup.lift_apply_of,AddMonoidHom.zero_apply] using h T
  · intro h T
    have H := DFunLike.congr_fun h (FreeAbelianGroup.of T)
    rw [AddMonoidHom.comp_apply,ktSingularBoundaryTwo_generator,map_add,map_sub] at H
    simpa only [actualEdgeLinear,FreeAbelianGroup.lift_apply_of,AddMonoidHom.zero_apply] using H

theorem actualEdgeCocycle_constant (c : ActualEdgeCochain X K) (hc : actualEdgeCocycle c) (x : X) :
    c (ktSingularConstant 1 x) = 0 := by
  have hf (i : Fin 3) :
      ktSingularFace (ktSingularConstant 2 x) i = ktSingularConstant 1 x := by
    ext u
    rfl
  simpa only [hf,sub_self,zero_add] using hc (ktSingularConstant 2 x)

/-- The degree-zero coboundary on a genuine edge, with its original orientation. -/
def actualEdgeCoboundary (u : X → K) : ActualEdgeCochain X K :=
  fun e ↦ u (e (ktSingularVertex 1 1)) - u (e (ktSingularVertex 1 0))

theorem actualEdgeCoboundary_actual_boundary (u : X → K) :
    actualEdgeLinear (actualEdgeCoboundary u) =
      (FreeAbelianGroup.lift (fun v : KTSingularSimplex X 0 ↦ u (v (ktSingularVertex 0 0)))).comp
        (ktSingularBoundaryOne X) := by
  apply FreeAbelianGroup.lift_ext
  intro e
  rw [AddMonoidHom.comp_apply,ktSingularBoundaryOne_generator,map_sub]
  simp only [actualEdgeLinear,FreeAbelianGroup.lift_apply_of]
  rfl

def actualEdgePullback (p : C(X,Y)) (c : ActualEdgeCochain Y K) : ActualEdgeCochain X K :=
  fun e ↦ c (p.comp e)

theorem actualEdgePullback_coboundary (p : C(X,Y)) (v : Y → K) :
    actualEdgePullback p (actualEdgeCoboundary v) = actualEdgeCoboundary (v ∘ p) :=
  rfl

private theorem actualPathEdge_zero {x y : X} (γ : Path x y) :
    ktSingularPathEdge γ (ktSingularVertex 1 0) = x := by
  change γ (ktSingularEdgeClock (ktSingularVertex 1 0)) = x
  rw [ktSingularEdgeClock_zero,γ.source]

private theorem actualPathEdge_one {x y : X} (γ : Path x y) :
    ktSingularPathEdge γ (ktSingularVertex 1 1) = y := by
  change γ (ktSingularEdgeClock (ktSingularVertex 1 1)) = y
  rw [ktSingularEdgeClock_one,γ.target]

end LiteralCochains

section ActualBorel

variable (G P E : Type*) [AddGroup G] [AddAction G P] [AddAction G E]
  [TopologicalSpace P] [TopologicalSpace E] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [ContinuousVAdd G P] [ContinuousVAdd G E]
  {ι : Type*} (opens : ι → Set (OrbitSpace G P))
  (charts : ∀ i, PrincipalOpenCoordinates G P (opens i))
  (covers : ∀ b, ∃ i, b ∈ opens i)

omit [TopologicalSpace G] [IsTopologicalAddGroup G] [ContinuousVAdd G P] [ContinuousVAdd G E] in
def actualBorelEdgeProjection : C(BorelSpace G P E,OrbitSpace G P) :=
  ⟨borelProjection G P E,borelProjection_continuous G P E⟩

include opens charts covers in
/-- Given a lift of vertex zero, lift the same entire continuous singular edge. -/
theorem actualBorelProjection_lift_singularEdge (e : KTSingularSimplex (OrbitSpace G P) 1)
    (q : BorelSpace G P E) (hq : borelProjection G P E q = e (ktSingularVertex 1 0)) :
    ∃ L : KTSingularSimplex (BorelSpace G P E) 1,
      L (ktSingularVertex 1 0) = q ∧ (actualBorelEdgeProjection G P E).comp L = e := by
  let γ := ktSingularEdgePath e
  obtain ⟨g,hg0,hg⟩ := actualBorelProjection_lift_given_path G P E opens charts covers
    γ.toContinuousMap q (hq.trans γ.source.symm)
  refine ⟨g.comp ktSingularEdgeClock,?_,?_⟩
  · change g (ktSingularEdgeClock (ktSingularVertex 1 0)) = q
    rwa [ktSingularEdgeClock_zero]
  · ext s
    change borelProjection G P E (g (ktSingularEdgeClock s)) = e s
    rw [hg]
    exact congrArg (fun h : KTSingularSimplex (OrbitSpace G P) 1 ↦ h s)
      (ktSingularPathEdge_edgePath e)

include opens charts covers in
/-- The entire path between two points of a fiber stays in that true fiber.
This is stronger than merely being joined in the total space. -/
theorem actualBorelProjection_verticalPath [PathConnectedSpace E]
    {q r : BorelSpace G P E} (h : borelProjection G P E q = borelProjection G P E r) :
    ∃ γ : Path q r, ∀ s, borelProjection G P E (γ s) = borelProjection G P E q := by
  let b := borelProjection G P E q
  obtain ⟨i,hi⟩ := covers b
  let T := actualBorelTrivialization G P E (charts i)
  have hb : b ∈ T.baseSet := hi
  have hq : q ∈ T.source := T.mem_source.mpr hb
  have hr : r ∈ T.source := T.mem_source.mpr (h ▸ hb)
  let η := PathConnectedSpace.somePath (T q).2 (T r).2
  let F : I → OrbitSpace G P × E := fun s ↦ (b,η s)
  have hF : Continuous F := continuous_const.prodMk η.continuous
  have ht (s : I) : F s ∈ T.target := T.mem_target.mpr hb
  let L := T.toOpenPartialHomeomorph.symm ∘ F
  have hL : Continuous L := T.continuousOn_invFun.comp_continuous hF ht
  have hL0 : L 0 = q := by
    change T.toOpenPartialHomeomorph.symm (b,η 0) = q
    rw [η.source,show (b,(T q).2) = T q from Prod.ext (T.coe_fst hq).symm rfl]
    exact T.toOpenPartialHomeomorph.left_inv hq
  have hL1 : L 1 = r := by
    change T.toOpenPartialHomeomorph.symm (b,η 1) = r
    rw [η.target,show (b,(T r).2) = T r from Prod.ext (h.trans (T.coe_fst hr).symm) rfl]
    exact T.toOpenPartialHomeomorph.left_inv hr
  exact ⟨{ toContinuousMap := ⟨L,hL⟩, source' := hL0, target' := hL1 },
    fun s ↦ T.proj_symm_apply (ht s)⟩

omit [TopologicalSpace G] [IsTopologicalAddGroup G] [ContinuousVAdd G P] [ContinuousVAdd G E] in
private theorem actualBorelEdgeProjection_surjective [Nonempty E] :
    Surjective (actualBorelEdgeProjection G P E) := by
  intro b
  obtain ⟨p,hp⟩ : ∃ p : P, orbitMk G P p = b := Quot.mk_surjective b
  let e : E := Classical.choice inferInstance
  exact ⟨borelMk G P E (p,e),(borelProjection_mk G P E p e).trans hp⟩

variable {K : Type*} [AddCommGroup K]

include opens charts covers in
/-- Relative degree-one exactness is reflected by the actual Borel projection.
The descended primitive genuinely factors the given upstairs primitive, and
vanishes on the literal subset when the given primitive is relative. -/
theorem actualBorelRelativeEdge_coboundary_reflect [PathConnectedSpace E]
    (A : Set (OrbitSpace G P)) (c : ActualEdgeCochain (OrbitSpace G P) K) (hc : actualEdgeCocycle c)
    (u : BorelSpace G P E → K) (hu : ∀ q, borelProjection G P E q ∈ A → u q = 0)
    (heq : actualEdgePullback (actualBorelEdgeProjection G P E) c = actualEdgeCoboundary u) :
    ∃ v : OrbitSpace G P → K, (∀ b ∈ A, v b = 0) ∧
      u = v ∘ borelProjection G P E ∧ c = actualEdgeCoboundary v := by
  have hfiber {q r : BorelSpace G P E}
      (h : borelProjection G P E q = borelProjection G P E r) : u q = u r := by
    obtain ⟨γ,hγ⟩ := actualBorelProjection_verticalPath G P E opens charts covers h
    let e := ktSingularPathEdge γ
    have hconst : (actualBorelEdgeProjection G P E).comp e =
        ktSingularConstant 1 (borelProjection G P E q) := by
      ext s
      exact hγ (ktSingularEdgeClock s)
    have he := congrFun heq e
    change c ((actualBorelEdgeProjection G P E).comp e) =
      u (e (ktSingularVertex 1 1)) - u (e (ktSingularVertex 1 0)) at he
    rw [hconst,actualEdgeCocycle_constant c hc,
      actualPathEdge_one γ,actualPathEdge_zero γ] at he
    exact (sub_eq_zero.mp he.symm).symm
  let s := (actualBorelEdgeProjection_surjective G P E).hasRightInverse.choose
  have hs (b : OrbitSpace G P) : borelProjection G P E (s b) = b :=
    (actualBorelEdgeProjection_surjective G P E).hasRightInverse.choose_spec b
  let v : OrbitSpace G P → K := u ∘ s
  have hfactor (q : BorelSpace G P E) : u q = v (borelProjection G P E q) :=
    hfiber (hs (borelProjection G P E q)).symm
  refine ⟨v,fun b hb ↦ hu (s b) (by simpa only [hs] using hb),funext hfactor,?_⟩
  funext e
  obtain ⟨L,_,hL⟩ := actualBorelProjection_lift_singularEdge G P E opens charts covers e
    (s (e (ktSingularVertex 1 0))) (hs (e (ktSingularVertex 1 0)))
  have hLv (i : Fin 2) : borelProjection G P E (L (ktSingularVertex 1 i)) =
      e (ktSingularVertex 1 i) :=
    congrArg (fun f : KTSingularSimplex (OrbitSpace G P) 1 ↦ f (ktSingularVertex 1 i)) hL
  calc
    c e = c ((actualBorelEdgeProjection G P E).comp L) := congrArg c hL.symm
    _ = u (L (ktSingularVertex 1 1)) - u (L (ktSingularVertex 1 0)) := congrFun heq L
    _ = actualEdgeCoboundary v e := by
      rw [hfactor (L (ktSingularVertex 1 1)),hfactor (L (ktSingularVertex 1 0)),hLv 1,hLv 0]
      rfl

include opens charts covers in
/-- For a closed actual cochain, its being a relative coboundary is equivalent
to its genuine pullback being one. No surjectivity on cohomology is asserted. -/
theorem actualBorelRelativeEdge_coboundary_iff [PathConnectedSpace E]
    (A : Set (OrbitSpace G P)) (c : ActualEdgeCochain (OrbitSpace G P) K) (hc : actualEdgeCocycle c) :
    (∃ u : BorelSpace G P E → K, (∀ q, borelProjection G P E q ∈ A → u q = 0) ∧
      actualEdgePullback (actualBorelEdgeProjection G P E) c = actualEdgeCoboundary u) ↔
    (∃ v : OrbitSpace G P → K, (∀ b ∈ A, v b = 0) ∧ c = actualEdgeCoboundary v) := by
  constructor
  · rintro ⟨u,hu,he⟩
    obtain ⟨v,hv,_,he'⟩ :=
      actualBorelRelativeEdge_coboundary_reflect G P E opens charts covers A c hc u hu he
    exact ⟨v,hv,he'⟩
  · rintro ⟨v,hv,rfl⟩
    exact ⟨v ∘ borelProjection G P E,fun q hq ↦ hv _ hq,
      actualEdgePullback_coboundary (actualBorelEdgeProjection G P E) v⟩

end ActualBorel

#print axioms actualEdgeCocycle_iff_actual_boundary
#print axioms actualEdgeCocycle_constant
#print axioms actualEdgeCoboundary_actual_boundary
#print axioms actualBorelProjection_lift_singularEdge
#print axioms actualBorelProjection_verticalPath
#print axioms actualBorelRelativeEdge_coboundary_reflect
#print axioms actualBorelRelativeEdge_coboundary_iff
end CannasHarness.Smooth.HW23ActualBorelRelativeEdge
