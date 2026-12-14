import CannasHarness.HW23ActualTrivialDiagonalBorel
import Mathlib.Topology.Maps.OpenQuotient
import Mathlib.Topology.Algebra.ConstMulAction

/-! HW23 #2(c), the actual diagonal Borel quotient over a genuine principal
open chart. Its restricted quotient map is open, and the explicit phase
coordinate and inverse hold on every actual representative. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
noncomputable section
open Set Function Topology
open scoped Topology

namespace CannasHarness.Smooth.HW23ActualLocalBorel

open CannasHarness.Smooth.HW23ActualTrivialBorel

variable (G P E : Type*) [AddGroup G] [AddAction G P] [AddAction G E]

abbrev OrbitSpace := Quotient (AddAction.orbitRel G P)
abbrev BorelSpace := Quotient (AddAction.orbitRel G (P × E))

/-- Literal quotient projections, on `P` and on its actual diagonal product. -/
def orbitMk (p : P) : OrbitSpace G P := Quotient.mk (AddAction.orbitRel G P) p

def borelMk (z : P × E) : BorelSpace G P E := Quotient.mk (AddAction.orbitRel G (P × E)) z

theorem orbitMk_vadd (g : G) (p : P) : orbitMk G P (g +ᵥ p) = orbitMk G P p :=
  Quotient.sound (AddAction.orbitRel_apply.mpr (AddAction.mem_orbit p g))

/-- Literal Borel projection, obtained from the first coordinate of the
diagonal pair. -/
def borelProjection : BorelSpace G P E → OrbitSpace G P :=
  Quotient.lift (fun z : P × E => orbitMk G P z.1) (by
    intro a b hab
    obtain ⟨g,hg⟩ := AddAction.mem_orbit_iff.mp (AddAction.orbitRel_apply.mp hab)
    have ht : g +ᵥ b.1 = a.1 := congrArg Prod.fst hg
    rw [← ht,orbitMk_vadd])

theorem borelProjection_mk (p : P) (e : E) :
    borelProjection G P E (borelMk G P E (p,e)) = orbitMk G P p :=
  rfl

abbrev PrincipalRegion (U : Set (OrbitSpace G P)) := {p : P // orbitMk G P p ∈ U}

abbrev RawBorelRegion (U : Set (OrbitSpace G P)) := {z : P × E // orbitMk G P z.1 ∈ U}

abbrev BorelRegion (U : Set (OrbitSpace G P)) := {q : BorelSpace G P E // borelProjection G P E q ∈ U}

def regionVAdd (U : Set (OrbitSpace G P)) (g : G) (p : PrincipalRegion G P U) :
    PrincipalRegion G P U :=
  ⟨g +ᵥ (p : P),by rw [orbitMk_vadd]; exact p.property⟩

def restrictedBorelMk (U : Set (OrbitSpace G P)) (z : RawBorelRegion G P E U) :
    BorelRegion G P E U :=
  ⟨borelMk G P E z.1,z.property⟩

theorem restrictedBorelMk_surjective (U : Set (OrbitSpace G P)) :
    Surjective (restrictedBorelMk G P E U) := by
  intro q
  obtain ⟨z,hz⟩ := Quot.mk_surjective (q : BorelSpace G P E)
  have hz' : borelMk G P E z = q := hz
  have hzU : orbitMk G P z.1 ∈ U := by
    rw [← borelProjection_mk G P E z.1 z.2,hz']
    exact q.property
  exact ⟨⟨z,hzU⟩,Subtype.ext hz'⟩

variable [TopologicalSpace G] [IsTopologicalAddGroup G]
  [TopologicalSpace P] [TopologicalSpace E]

/-- Genuine principal coordinate data over the actual open orbit-space
subset, with the true base projection and true additive phase law. This
does not posit a chart on the Borel quotient. -/
structure PrincipalOpenCoordinates (U : Set (OrbitSpace G P)) where
  base_open : IsOpen U
  coordinates : PrincipalRegion G P U ≃ₜ U × G
  over_base : ∀ p, (coordinates p).1 = ⟨orbitMk G P p,p.property⟩
  phase_action : ∀ (g : G) (p : PrincipalRegion G P U),
    coordinates (regionVAdd G P U g p) = ((coordinates p).1,g + (coordinates p).2)

omit [TopologicalSpace G] [IsTopologicalAddGroup G] in
theorem orbitMk_continuous : Continuous (orbitMk G P) := continuous_quotient_mk'

omit [TopologicalSpace G] [IsTopologicalAddGroup G] in
theorem borelProjection_continuous : Continuous (borelProjection G P E) :=
  ((orbitMk_continuous G P).comp continuous_fst).quotient_lift _

omit [TopologicalSpace G] [IsTopologicalAddGroup G] in
theorem restrictedBorelMk_continuous (U : Set (OrbitSpace G P)) :
    Continuous (restrictedBorelMk G P E U) :=
  (continuous_quotient_mk'.comp continuous_subtype_val).subtype_mk _

variable [ContinuousVAdd G P] [ContinuousVAdd G E]

omit [IsTopologicalAddGroup G] in
/-- The actual restricted map is an open quotient map. Use openness of the
native diagonal orbit map and of the source restriction, without importing
the unavailable broad local-at-target module. -/
theorem restrictedBorelMk_isOpenQuotientMap {U : Set (OrbitSpace G P)} (hU : IsOpen U) :
    IsOpenQuotientMap (restrictedBorelMk G P E U) := by
  have hs : IsOpen ((fun z : P × E => orbitMk G P z.1) ⁻¹' U) :=
    hU.preimage ((orbitMk_continuous G P).comp continuous_fst)
  have hq : IsOpenQuotientMap (borelMk G P E) :=
    AddAction.isOpenQuotientMap_quotientMk
  have ho : IsOpenMap (borelMk G P E) := hq.isOpenMap
  refine ⟨restrictedBorelMk_surjective G P E U,restrictedBorelMk_continuous G P E U,?_⟩
  exact (ho.comp hs.isOpenMap_subtype_val).subtype_mk _

variable {U : Set (OrbitSpace G P)} (C : PrincipalOpenCoordinates G P U)

/-- On an actual restricted representative, remove the phase using the same
literal representative operation as the previously verified trivial bundle. -/
def localBorelRepresentative (z : RawBorelRegion G P E U) : U × E :=
  let p : PrincipalRegion G P U := ⟨z.1.1,z.property⟩
  let c := C.coordinates p
  trivialBorelRepresentative G U E (c.1,c.2,z.1.2)

omit [ContinuousVAdd G P] in
theorem localBorelRepresentative_continuous :
    Continuous (localBorelRepresentative G P E C) := by
  have hp : Continuous (fun z : RawBorelRegion G P E U =>
      (⟨z.1.1,z.property⟩ : PrincipalRegion G P U)) :=
    (continuous_fst.comp continuous_subtype_val).subtype_mk _
  have hc := C.coordinates.continuous.comp hp
  have he : Continuous (fun z : RawBorelRegion G P E U => z.1.2) :=
    continuous_snd.comp continuous_subtype_val
  exact hc.fst.prodMk (hc.snd.neg.vadd he)

omit [IsTopologicalAddGroup G] [TopologicalSpace E] [ContinuousVAdd G P] [ContinuousVAdd G E] in
theorem localBorelRepresentative_respects (z w : RawBorelRegion G P E U)
    (h : restrictedBorelMk G P E U z = restrictedBorelMk G P E U w) :
    localBorelRepresentative G P E C z = localBorelRepresentative G P E C w := by
  have hq : borelMk G P E z.1 = borelMk G P E w.1 := congrArg Subtype.val h
  have hre : AddAction.orbitRel G (P × E) z.1 w.1 := Quotient.exact hq
  obtain ⟨g,hg⟩ := AddAction.mem_orbit_iff.mp (AddAction.orbitRel_apply.mp hre)
  let p : PrincipalRegion G P U := ⟨z.1.1,z.property⟩
  let q : PrincipalRegion G P U := ⟨w.1.1,w.property⟩
  have hp : regionVAdd G P U g q = p := Subtype.ext (congrArg Prod.fst hg)
  have he : g +ᵥ w.1.2 = z.1.2 := congrArg Prod.snd hg
  have hC : C.coordinates p = ((C.coordinates q).1,g + (C.coordinates q).2) :=
    by rw [← hp]; exact C.phase_action g q
  apply trivialBorelRepresentative_respects G U E
  change ∃ a : G, ((C.coordinates q).1,a + (C.coordinates q).2,a +ᵥ w.1.2) =
    ((C.coordinates p).1,(C.coordinates p).2,z.1.2)
  exact ⟨g,by rw [hC,he]⟩

/-- Actual center representative: use the phase zero point from the inverse
of the given principal chart, retaining the original second coordinate. -/
def localBorelCenterRepresentative (z : U × E) : RawBorelRegion G P E U :=
  let p := C.coordinates.symm (z.1,0)
  ⟨(p.1,z.2),p.property⟩

omit [AddAction G E] [IsTopologicalAddGroup G] [ContinuousVAdd G P] [ContinuousVAdd G E] in
theorem localBorelCenterRepresentative_continuous :
    Continuous (localBorelCenterRepresentative G P E C) := by
  have hp : Continuous (fun z : U × E => (C.coordinates.symm (z.1,0) : P)) :=
    (C.coordinates.symm.continuous.comp (continuous_fst.prodMk continuous_const)).subtype_val
  exact (hp.prodMk continuous_snd).subtype_mk _

private def localBorelEval (q : BorelRegion G P E U) : U × E :=
  localBorelRepresentative G P E C (Classical.choose (restrictedBorelMk_surjective G P E U q))

omit [IsTopologicalAddGroup G] [TopologicalSpace E] [ContinuousVAdd G P] [ContinuousVAdd G E] in
private theorem localBorelEval_mk (z : RawBorelRegion G P E U) :
    localBorelEval G P E C (restrictedBorelMk G P E U z) = localBorelRepresentative G P E C z :=
  localBorelRepresentative_respects G P E C _ _
    (Classical.choose_spec
      (restrictedBorelMk_surjective G P E U (restrictedBorelMk G P E U z)))

/-- Actual native Borel local trivialization over the given principal open
chart, including the genuine restricted quotient topology. -/
def actualLocalBorelHomeo : BorelRegion G P E U ≃ₜ U × E where
  toFun := localBorelEval G P E C
  invFun := restrictedBorelMk G P E U ∘ localBorelCenterRepresentative G P E C
  left_inv q := by
    obtain ⟨z,rfl⟩ := restrictedBorelMk_surjective G P E U q
    change restrictedBorelMk G P E U
      (localBorelCenterRepresentative G P E C (localBorelEval G P E C
        (restrictedBorelMk G P E U z))) = restrictedBorelMk G P E U z
    rw [localBorelEval_mk]
    let p : PrincipalRegion G P U := ⟨z.1.1,z.property⟩
    let g := (C.coordinates p).2
    let c := C.coordinates.symm ((C.coordinates p).1,0)
    have hc : C.coordinates (regionVAdd G P U (-g) p) = ((C.coordinates p).1,0) := by
      rw [C.phase_action]
      simp only [g,neg_add_cancel]
    have hc' : regionVAdd G P U (-g) p = c :=
      C.coordinates.injective (hc.trans (C.coordinates.apply_symm_apply _).symm)
    apply Subtype.ext
    apply Quotient.sound
    apply AddAction.orbitRel_apply.mpr
    apply AddAction.mem_orbit_iff.mpr
    refine ⟨-g,?_⟩
    apply Prod.ext
    · exact congrArg Subtype.val hc'
    · rfl
  right_inv z := by
    change localBorelEval G P E C (restrictedBorelMk G P E U
      (localBorelCenterRepresentative G P E C z)) = z
    rw [localBorelEval_mk]
    change trivialBorelRepresentative G U E
      ((C.coordinates (C.coordinates.symm (z.1,0))).1,
        (C.coordinates (C.coordinates.symm (z.1,0))).2,z.2) = z
    rw [C.coordinates.apply_symm_apply]
    rcases z with ⟨b,e⟩
    simp [trivialBorelRepresentative]
  continuous_toFun := by
    apply (restrictedBorelMk_isOpenQuotientMap G P E C.base_open).continuous_comp_iff.mp
    exact (localBorelRepresentative_continuous G P E C).congr
      (fun z => (localBorelEval_mk G P E C z).symm)
  continuous_invFun :=
    (restrictedBorelMk_continuous G P E U).comp (localBorelCenterRepresentative_continuous G P E C)

theorem actualLocalBorelHomeo_mk (p : PrincipalRegion G P U) (e : E) :
    actualLocalBorelHomeo G P E C (restrictedBorelMk G P E U ⟨(p.1,e),p.property⟩) =
      ((C.coordinates p).1,-(C.coordinates p).2 +ᵥ e) :=
  localBorelEval_mk G P E C _

theorem actualLocalBorelHomeo_symm_center (b : U) (e : E) :
    ((actualLocalBorelHomeo G P E C).symm (b,e) : BorelSpace G P E) =
      borelMk G P E ((C.coordinates.symm (b,0)).1,e) :=
  rfl

theorem actualLocalBorelHomeo_over_base (q : BorelRegion G P E U) :
    (actualLocalBorelHomeo G P E C q).1 = ⟨borelProjection G P E q,q.property⟩ := by
  obtain ⟨z,rfl⟩ := restrictedBorelMk_surjective G P E U q
  let p : PrincipalRegion G P U := ⟨z.1.1,z.property⟩
  change (actualLocalBorelHomeo G P E C
    (restrictedBorelMk G P E U ⟨(p.1,z.1.2),p.property⟩)).1 =
      (⟨orbitMk G P p,p.property⟩ : U)
  rw [actualLocalBorelHomeo_mk]
  exact C.over_base p

omit [TopologicalSpace G] [IsTopologicalAddGroup G] [ContinuousVAdd G P] [ContinuousVAdd G E] in
theorem actualLocalBorelRegion_isOpen (hU : IsOpen U) : IsOpen (borelProjection G P E ⁻¹' U) :=
  hU.preimage (borelProjection_continuous G P E)

#print axioms borelProjection_continuous
#print axioms restrictedBorelMk_isOpenQuotientMap
#print axioms actualLocalBorelHomeo
#print axioms actualLocalBorelHomeo_mk
#print axioms actualLocalBorelHomeo_symm_center
#print axioms actualLocalBorelHomeo_over_base

end CannasHarness.Smooth.HW23ActualLocalBorel
