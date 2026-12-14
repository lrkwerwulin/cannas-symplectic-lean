import CannasHarness.HW23ActualBorelRelativeEdge

/-! HW23(2c), footnote 20. The literal relative singular cohomology group in
degree one is the kernel/image quotient of the original signed generator
complex. The genuinely induced Borel projection pullback is injective. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 440000

noncomputable section
open Set Function

namespace CannasHarness.Smooth.HW23ActualBorelRelativeHOne

open CannasHarness.Smooth.HW23ActualLocalBorel
open CannasHarness.Smooth.HW23ActualBorelRelativeEdge
open CannasHarness.Ch17ActualKodairaThurston

section RelativeChainCochains

variable {X Y K : Type*} [TopologicalSpace X] [TopologicalSpace Y] [AddCommGroup K]

def actualRelativeSimplexIncl (A : Set X) (n : ℕ) :
    KTSingularSimplex A n → KTSingularSimplex X n :=
  fun t ↦ (⟨Subtype.val,continuous_subtype_val⟩ : C(A,X)).comp t

/-- Cochains annihilating the singular generators supported entirely in the
given subspace; they are functions on the original continuous simplexes. -/
def actualRelativeCochainGroup (X : Type*) [TopologicalSpace X]
    (A : Set X) (K : Type*) [AddCommGroup K] (n : ℕ) :
    AddSubgroup (KTSingularSimplex X n → K) where
  carrier := {c | ∀ e : KTSingularSimplex X n, (∀ s, e s ∈ A) → c e = 0}
  zero_mem' := fun _ _ ↦ rfl
  add_mem' := by
    intro c d hc hd e he
    change c e + d e = 0
    rw [hc e he,hd e he,add_zero]
  neg_mem' := by
    intro c hc e he
    change -c e = 0
    rw [hc e he,neg_zero]

abbrev ActualRelativeCochain (X : Type*) [TopologicalSpace X]
    (A : Set X) (K : Type*) [AddCommGroup K] (n : ℕ) :=
  ↥(actualRelativeCochainGroup X A K n)

/-- The relative support test is exactly annihilation of the image of all
literal subspace singular chains, not a condition on just their vertices. -/
theorem actualRelativeCochain_iff_annihilates (A : Set X) (n : ℕ)
    (c : KTSingularSimplex X n → K) :
    c ∈ actualRelativeCochainGroup X A K n ↔
      (FreeAbelianGroup.lift c).comp (FreeAbelianGroup.map (actualRelativeSimplexIncl A n)) = 0 := by
  constructor
  · intro hc
    apply FreeAbelianGroup.lift_ext
    intro e
    rw [AddMonoidHom.comp_apply,FreeAbelianGroup.map_of_apply,FreeAbelianGroup.lift_apply_of,
      AddMonoidHom.zero_apply]
    exact hc _ (fun s ↦ (e s).property)
  · intro h e he
    let t : KTSingularSimplex A n := ⟨fun s ↦ ⟨e s,he s⟩,e.continuous.subtype_mk he⟩
    have hte : actualRelativeSimplexIncl A n t = e := by ext s; rfl
    have hv := DFunLike.congr_fun h (FreeAbelianGroup.of t)
    rw [AddMonoidHom.comp_apply,FreeAbelianGroup.map_of_apply,FreeAbelianGroup.lift_apply_of,
      AddMonoidHom.zero_apply,hte] at hv
    exact hv

variable (A : Set X) (B : Set Y)

def actualRelativeVertexCochain (v : X → K) (hv : ∀ b ∈ A, v b = 0) :
    ActualRelativeCochain X A K 0 :=
  ⟨fun s ↦ v (s (ktSingularVertex 0 0)),fun _ h ↦ hv _ (h _)⟩

/-- Degree zero uses target minus source, i.e. the actual first singular boundary. -/
def actualRelativeDeltaZero : ActualRelativeCochain X A K 0 →+ ActualRelativeCochain X A K 1 where
  toFun v := ⟨actualEdgeCoboundary (fun b ↦ v.val (ktSingularConstant 0 b)),by
    intro e he
    change v.val (ktSingularConstant 0 (e (ktSingularVertex 1 1))) -
      v.val (ktSingularConstant 0 (e (ktSingularVertex 1 0))) = 0
    rw [v.property _ (fun _ ↦ he _),v.property _ (fun _ ↦ he _),sub_zero]⟩
  map_zero' := by
    apply Subtype.ext
    funext e
    exact sub_zero 0
  map_add' v w := by
    apply Subtype.ext
    funext e
    let z (j : Fin 2) := ktSingularConstant 0 (e (ktSingularVertex 1 j))
    change (v.val (z 1) + w.val (z 1)) - (v.val (z 0) + w.val (z 0)) =
      (v.val (z 1) - v.val (z 0)) + (w.val (z 1) - w.val (z 0))
    abel

/-- Degree one uses the original alternating sum of the three native cofaces. -/
def actualRelativeDeltaOne : ActualRelativeCochain X A K 1 →+ ActualRelativeCochain X A K 2 where
  toFun c := ⟨fun t ↦ c.val (ktSingularFace t 0) - c.val (ktSingularFace t 1) +
    c.val (ktSingularFace t 2), by
      intro t ht
      change c.val (ktSingularFace t 0) - c.val (ktSingularFace t 1) + c.val (ktSingularFace t 2) = 0
      have h (i : Fin 3) : c.val (ktSingularFace t i) = 0 :=
        c.property _ (fun s ↦ ht (ktSingularCoface i s))
      rw [h 0,h 1,h 2,sub_zero,add_zero]⟩
  map_zero' := by
    apply Subtype.ext
    funext t
    change (0 : K) - 0 + 0 = 0
    simp
  map_add' c d := by
    apply Subtype.ext
    funext t
    let f (i : Fin 3) := ktSingularFace t i
    change (c.val (f 0) + d.val (f 0)) - (c.val (f 1) + d.val (f 1)) +
      (c.val (f 2) + d.val (f 2)) = (c.val (f 0) - c.val (f 1) + c.val (f 2)) +
      (d.val (f 0) - d.val (f 1) + d.val (f 2))
    abel

theorem actualRelativeDeltaOne_zero_iff (c : ActualRelativeCochain X A K 1) :
    actualRelativeDeltaOne A c = 0 ↔ actualEdgeCocycle c.val := by
  constructor
  · intro h t
    exact congrArg (fun d : ActualRelativeCochain X A K 2 ↦ d.val t) h
  · intro h
    exact Subtype.ext (funext h)

/-- Zero composite is derived from the actual signed singular-chain equation ∂₁∂₂ = 0. -/
theorem actualRelativeDelta_comp_zero :
    (actualRelativeDeltaOne A).comp (actualRelativeDeltaZero A) =
      (0 : ActualRelativeCochain X A K 0 →+ ActualRelativeCochain X A K 2) := by
  apply AddMonoidHom.ext
  intro v
  change actualRelativeDeltaOne A (actualRelativeDeltaZero A v) = 0
  apply (actualRelativeDeltaOne_zero_iff A _).mpr
  change actualEdgeCocycle (actualEdgeCoboundary (fun b ↦ v.val (ktSingularConstant 0 b)))
  apply (actualEdgeCocycle_iff_actual_boundary _).mpr
  rw [actualEdgeCoboundary_actual_boundary,AddMonoidHom.comp_assoc,ktSingularBoundaryOne_comp_two]
  exact AddMonoidHom.comp_zero _

/-- Pullback of actual relative cochains is composition on every genuine simplex.
The support proof uses that the entire simplex, rather than its vertices, lands in A. -/
def actualRelativeCochainPullback (p : C(X,Y)) (hp : MapsTo p A B) (n : ℕ) :
    ActualRelativeCochain Y B K n →+ ActualRelativeCochain X A K n where
  toFun c := ⟨fun e ↦ c.val (p.comp e),fun _ he ↦ c.property _ (fun s ↦ hp (he s))⟩
  map_zero' := rfl
  map_add' _ _ := rfl

theorem actualRelativeDeltaZero_pullback (p : C(X,Y)) (hp : MapsTo p A B)
    (v : ActualRelativeCochain Y B K 0) :
    actualRelativeDeltaZero A (actualRelativeCochainPullback A B p hp 0 v) =
      actualRelativeCochainPullback A B p hp 1 (actualRelativeDeltaZero B v) :=
  rfl

theorem actualRelativeDeltaOne_pullback (p : C(X,Y)) (hp : MapsTo p A B)
    (c : ActualRelativeCochain Y B K 1) :
    actualRelativeDeltaOne A (actualRelativeCochainPullback A B p hp 1 c) =
      actualRelativeCochainPullback A B p hp 2 (actualRelativeDeltaOne B c) :=
  rfl

abbrev ActualRelativeCocyclesOne :=
  (actualRelativeDeltaOne A :
    ActualRelativeCochain X A K 1 →+ ActualRelativeCochain X A K 2).ker

def actualRelativeDeltaIntoCocycles :
    ActualRelativeCochain X A K 0 →+ ActualRelativeCocyclesOne (K := K) A :=
  (actualRelativeDeltaZero A).codRestrict (ActualRelativeCocyclesOne (K := K) A) fun v ↦
    DFunLike.congr_fun (actualRelativeDelta_comp_zero (K := K) A) v

/-- The actual kernel/range quotient of the relative signed cochain differentials. -/
abbrev ActualRelativeHOne (X : Type*) [TopologicalSpace X] (A : Set X)
    (K : Type*) [AddCommGroup K] :=
  ActualRelativeCocyclesOne (K := K) A ⧸ (actualRelativeDeltaIntoCocycles (K := K) A).range

def actualRelativeHOneClass :
    ActualRelativeCocyclesOne (K := K) A →+ ActualRelativeHOne X A K :=
  QuotientAddGroup.mk' (actualRelativeDeltaIntoCocycles (K := K) A).range

def actualRelativeCocyclesPullback (p : C(X,Y)) (hp : MapsTo p A B) :
    ActualRelativeCocyclesOne (K := K) B →+ ActualRelativeCocyclesOne (K := K) A where
  toFun c := ⟨actualRelativeCochainPullback A B p hp 1 c.val,by
    change actualRelativeDeltaOne A (actualRelativeCochainPullback A B p hp 1 c.val) = 0
    rw [actualRelativeDeltaOne_pullback A B p hp,c.property,map_zero]⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' c d := Subtype.ext (map_add _ c.val d.val)

theorem actualRelativeCocyclesPullback_boundary (p : C(X,Y)) (hp : MapsTo p A B)
    (v : ActualRelativeCochain Y B K 0) :
    actualRelativeCocyclesPullback A B p hp (actualRelativeDeltaIntoCocycles B v) =
      actualRelativeDeltaIntoCocycles A (actualRelativeCochainPullback A B p hp 0 v) :=
  Subtype.ext (actualRelativeDeltaZero_pullback A B p hp v).symm

/-- The actual cohomology class pullback, descended from the cochain pullback. -/
def actualRelativeHOnePullback (p : C(X,Y)) (hp : MapsTo p A B) :
    ActualRelativeHOne Y B K →+ ActualRelativeHOne X A K :=
  QuotientAddGroup.map
    (actualRelativeDeltaIntoCocycles (K := K) B).range
    (actualRelativeDeltaIntoCocycles (K := K) A).range
    (actualRelativeCocyclesPullback A B p hp) (by
      rintro _ ⟨v,rfl⟩
      exact ⟨actualRelativeCochainPullback A B p hp 0 v,
        (actualRelativeCocyclesPullback_boundary A B p hp v).symm⟩)

theorem actualRelativeHOnePullback_class (p : C(X,Y)) (hp : MapsTo p A B)
    (c : ActualRelativeCocyclesOne (K := K) B) :
    actualRelativeHOnePullback A B p hp (actualRelativeHOneClass B c) =
      actualRelativeHOneClass A (actualRelativeCocyclesPullback A B p hp c) :=
  rfl

end RelativeChainCochains

section ActualBorel

variable (G P E : Type*) [AddGroup G] [AddAction G P] [AddAction G E]
  [TopologicalSpace P] [TopologicalSpace E] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [ContinuousVAdd G P] [ContinuousVAdd G E]
  {ι : Type*} (opens : ι → Set (OrbitSpace G P))
  (charts : ∀ i, PrincipalOpenCoordinates G P (opens i))
  (covers : ∀ b, ∃ i, b ∈ opens i)
  (K : Type*) [AddCommGroup K]

omit [TopologicalSpace G] [IsTopologicalAddGroup G] [ContinuousVAdd G P] [ContinuousVAdd G E] in
/-- Pullback from the actual base pair to the diagonal quotient and true inverse-image subspace. -/
def actualBorelRelativeHOnePullback (A : Set (OrbitSpace G P)) :
    ActualRelativeHOne (OrbitSpace G P) A K →+
      ActualRelativeHOne (BorelSpace G P E) (borelProjection G P E ⁻¹' A) K :=
  actualRelativeHOnePullback _ _ (actualBorelEdgeProjection G P E) (fun _ h ↦ h)

include opens charts covers in
/-- This is injectivity of the genuine relative kernel/range quotient map, assuming
path-connected fibers and actual principal charts. Surjectivity is not inferred. -/
theorem actualBorelRelativeHOnePullback_injective [PathConnectedSpace E]
    (A : Set (OrbitSpace G P)) :
    Injective (actualBorelRelativeHOnePullback G P E K A) := by
  let W := borelProjection G P E ⁻¹' A
  let p := actualBorelEdgeProjection G P E
  have hp : MapsTo p W A := fun _ h ↦ h
  apply (injective_iff_map_eq_zero (actualBorelRelativeHOnePullback G P E K A)).mpr
  intro x hx
  obtain ⟨c,rfl⟩ :=
    (QuotientAddGroup.mk'_surjective (actualRelativeDeltaIntoCocycles (K := K) A).range) x
  change actualRelativeHOnePullback W A p hp (actualRelativeHOneClass A c) = 0 at hx
  rw [actualRelativeHOnePullback_class] at hx
  have hin :
      actualRelativeCocyclesPullback W A p hp c ∈
        (actualRelativeDeltaIntoCocycles (K := K) W).range :=
    (QuotientAddGroup.eq_zero_iff _).mp hx
  obtain ⟨u,hu⟩ := hin
  let g : BorelSpace G P E → K := fun q ↦ u.val (ktSingularConstant 0 q)
  have hg (q : BorelSpace G P E) (hq : borelProjection G P E q ∈ A) : g q = 0 :=
    u.property _ (fun _ ↦ hq)
  have hclosed : actualEdgeCocycle c.val.val := (actualRelativeDeltaOne_zero_iff A c.val).mp c.property
  have he : actualEdgePullback p c.val.val = actualEdgeCoboundary g :=
    congrArg (fun d : ActualRelativeCocyclesOne (K := K) W ↦ d.val.val) hu.symm
  obtain ⟨v,hv,_,h⟩ := actualBorelRelativeEdge_coboundary_reflect G P E opens charts covers
    A c.val.val hclosed g hg he
  have hc : c ∈ (actualRelativeDeltaIntoCocycles (K := K) A).range := by
    refine ⟨actualRelativeVertexCochain A v hv,?_⟩
    exact Subtype.ext (Subtype.ext h.symm)
  exact (QuotientAddGroup.eq_zero_iff _).mpr hc

end ActualBorel

#print axioms actualRelativeCochain_iff_annihilates
#print axioms actualRelativeDelta_comp_zero
#print axioms actualRelativeDeltaZero_pullback
#print axioms actualRelativeDeltaOne_pullback
#print axioms actualRelativeHOnePullback_class
#print axioms actualBorelRelativeHOnePullback_injective
end CannasHarness.Smooth.HW23ActualBorelRelativeHOne
