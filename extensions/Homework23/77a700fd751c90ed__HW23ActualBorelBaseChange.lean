import CannasHarness.HW23ActualPrincipalOpenBorel

/-! Arbitrary base change of the actual diagonal orbit quotient. Both the
pulled-back principal action and the target fiber product are literal. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
noncomputable section
open Set Function Topology

namespace CannasHarness.Smooth.HW23ActualBorelBaseChange

open CannasHarness.Smooth.HW23ActualLocalBorel

variable (G P E X : Type*) [AddGroup G] [AddAction G P] [AddAction G E]

abbrev PrincipalPullback (f : X → OrbitSpace G P) :=
  {z : X × P // f z.1 = orbitMk G P z.2}

variable (f : X → OrbitSpace G P)

/-- The true inherited action leaves the new base point unchanged. -/
scoped instance actualPullbackAddAction : AddAction G (PrincipalPullback G P X f) where
  vadd g z := ⟨(z.1.1,g +ᵥ z.1.2),by rw [orbitMk_vadd]; exact z.property⟩
  zero_vadd z := Subtype.ext (Prod.ext rfl (zero_vadd G z.1.2))
  add_vadd g h z := Subtype.ext (Prod.ext rfl (add_vadd g h z.1.2))

abbrev PullbackDiagonalQuotient :=
  Quotient (AddAction.orbitRel G (PrincipalPullback G P X f × E))

def actualBorelPullbackSet : Set (X × BorelSpace G P E) :=
  {z | f z.1 = borelProjection G P E z.2}

abbrev ActualBorelPullback := ↥(actualBorelPullbackSet G P E X f)

private def ambientComparison : X × (P × E) → X × BorelSpace G P E :=
  Prod.map id (borelMk G P E)

variable [TopologicalSpace P] [TopologicalSpace E] [TopologicalSpace X]

private def reassociatePullback :
    PrincipalPullback G P X f × E ≃ₜ
      ↥(ambientComparison G P E X ⁻¹' actualBorelPullbackSet G P E X f) where
  toFun z := ⟨(z.1.1.1,(z.1.1.2,z.2)),z.1.property⟩
  invFun z := (⟨(z.1.1,z.1.2.1),z.property⟩,z.1.2.2)
  left_inv z := rfl
  right_inv z := rfl
  continuous_toFun := by
    have h : Continuous (fun z : PrincipalPullback G P X f × E => z.1.1) :=
      continuous_subtype_val.comp continuous_fst
    exact (h.fst.prodMk (h.snd.prodMk continuous_snd)).subtype_mk _
  continuous_invFun := by
    have h : Continuous fun z : ↥(ambientComparison G P E X ⁻¹'
        actualBorelPullbackSet G P E X f) => z.1 := continuous_subtype_val
    exact ((h.fst.prodMk h.snd.fst).subtype_mk _).prodMk h.snd.snd

/-- The actual pair `((x,p),e)` is sent to `(x,[(p,e)])`. -/
def actualRawBorelBaseChange :
    PrincipalPullback G P X f × E → ActualBorelPullback G P E X f :=
  (actualBorelPullbackSet G P E X f).restrictPreimage (ambientComparison G P E X) ∘
    reassociatePullback G P E X f

private theorem isOpenMap_full_preimage {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {g : A → B} (hg : IsOpenMap g) (s : Set B) :
    IsOpenMap (s.restrictPreimage g) := by
  intro V hV
  obtain ⟨W,hW,rfl⟩ := isOpen_induced_iff.mp hV
  rw [image_restrictPreimage]
  exact (hg W hW).preimage continuous_subtype_val

theorem actualRawBorelBaseChange_continuous :
    Continuous (actualRawBorelBaseChange G P E X f) := by
  have hm : Continuous (ambientComparison G P E X) :=
    continuous_fst.prodMk (continuous_quotient_mk'.comp continuous_snd)
  exact hm.restrictPreimage.comp (reassociatePullback G P E X f).continuous

theorem actualRawBorelBaseChange_surjective :
    Surjective (actualRawBorelBaseChange G P E X f) := by
  intro q
  obtain ⟨z,hz⟩ := Quot.mk_surjective q.1.2
  have hz' : borelMk G P E z = q.1.2 := hz
  have he : f q.1.1 = orbitMk G P z.1 := by
    rw [← borelProjection_mk G P E z.1 z.2]
    rw [show borelMk G P E (z.1,z.2) = q.1.2 from hz']
    exact q.property
  refine ⟨(⟨(q.1.1,z.1),he⟩,z.2),Subtype.ext ?_⟩
  exact Prod.ext rfl hz'

/-- These are exactly the inherited diagonal orbits. -/
theorem actualRawBorelBaseChange_eq_iff (z w : PrincipalPullback G P X f × E) :
    actualRawBorelBaseChange G P E X f z = actualRawBorelBaseChange G P E X f w ↔
      AddAction.orbitRel G (PrincipalPullback G P X f × E) z w := by
  constructor
  · intro h
    have hh := congrArg (fun q : ActualBorelPullback G P E X f => q.1) h
    have hx : z.1.1.1 = w.1.1.1 :=
      congrArg (fun y : X × BorelSpace G P E => y.1) hh
    have hr : AddAction.orbitRel G (P × E) (z.1.1.2,z.2) (w.1.1.2,w.2) :=
      Quotient.exact (congrArg (fun y : X × BorelSpace G P E => y.2) hh)
    obtain ⟨g,hg⟩ := AddAction.mem_orbit_iff.mp (AddAction.orbitRel_apply.mp hr)
    apply AddAction.orbitRel_apply.mpr
    refine AddAction.mem_orbit_iff.mpr ⟨g,Prod.ext ?_ ?_⟩
    · exact Subtype.ext (Prod.ext hx.symm (congrArg (fun y : P × E => y.1) hg))
    · exact congrArg (fun y : P × E => y.2) hg
  · intro h
    obtain ⟨g,hg⟩ := AddAction.mem_orbit_iff.mp (AddAction.orbitRel_apply.mp h)
    apply Subtype.ext
    apply Prod.ext
    · exact (congrArg (fun v : PrincipalPullback G P X f × E => v.1.1.1) hg).symm
    · apply Quotient.sound
      apply AddAction.orbitRel_apply.mpr
      refine AddAction.mem_orbit_iff.mpr ⟨g,Prod.ext ?_ ?_⟩
      · exact congrArg (fun v : PrincipalPullback G P X f × E => v.1.1.2) hg
      · exact congrArg (fun v : PrincipalPullback G P X f × E => v.2) hg

variable [TopologicalSpace G] [ContinuousVAdd G P] [ContinuousVAdd G E]

scoped instance actualPullbackContinuousVAdd :
    ContinuousVAdd G (PrincipalPullback G P X f) where
  continuous_vadd := by
    have h : Continuous (fun z : G × PrincipalPullback G P X f => z.2.1) :=
      continuous_subtype_val.comp continuous_snd
    exact (h.fst.prodMk (continuous_fst.vadd h.snd)).subtype_mk _

theorem actualRawBorelBaseChange_isOpenQuotientMap :
    IsOpenQuotientMap (actualRawBorelBaseChange G P E X f) := by
  have ho : IsOpenQuotientMap (borelMk G P E) :=
    AddAction.isOpenQuotientMap_quotientMk
  have hamb : IsOpenMap (ambientComparison G P E X) :=
    IsOpenMap.id.prodMap ho.isOpenMap
  exact ⟨actualRawBorelBaseChange_surjective G P E X f,
    actualRawBorelBaseChange_continuous G P E X f,
    (isOpenMap_full_preimage hamb _).comp (reassociatePullback G P E X f).isOpenMap⟩

omit [TopologicalSpace G] [ContinuousVAdd G P] [ContinuousVAdd G E] in
def actualBorelBaseChangeMap : PullbackDiagonalQuotient G P E X f →
    ActualBorelPullback G P E X f :=
  Quotient.lift (actualRawBorelBaseChange G P E X f)
    (fun z w => (actualRawBorelBaseChange_eq_iff G P E X f z w).mpr)

omit [TopologicalSpace G] [ContinuousVAdd G P] [ContinuousVAdd G E] in
theorem actualBorelBaseChangeMap_bijective : Bijective (actualBorelBaseChangeMap G P E X f) := by
  constructor
  · intro q q' h
    obtain ⟨z,rfl⟩ := Quot.mk_surjective q
    obtain ⟨w,rfl⟩ := Quot.mk_surjective q'
    exact Quotient.sound ((actualRawBorelBaseChange_eq_iff G P E X f z w).mp h)
  · intro q
    obtain ⟨z,hz⟩ := actualRawBorelBaseChange_surjective G P E X f q
    exact ⟨Quotient.mk _ z,hz⟩

theorem actualBorelBaseChangeMap_isOpenMap :
    IsOpenMap (actualBorelBaseChangeMap G P E X f) := by
  intro U hU
  have hm : Surjective (Quotient.mk (AddAction.orbitRel G
      (PrincipalPullback G P X f × E))) := Quot.mk_surjective
  rw [← image_preimage_eq U hm,← image_comp]
  exact (actualRawBorelBaseChange_isOpenQuotientMap G P E X f).isOpenMap _
    (hU.preimage continuous_quotient_mk')

/-- Homeomorphism of the genuine associated diagonal quotient under any
base change, even without openness or continuity of that base map. -/
def actualBorelBaseChangeHomeo : PullbackDiagonalQuotient G P E X f ≃ₜ
    ActualBorelPullback G P E X f :=
  (Equiv.ofBijective _ (actualBorelBaseChangeMap_bijective G P E X f)).toHomeomorphOfContinuousOpen
    ((actualRawBorelBaseChange_continuous G P E X f).quotient_lift _)
    (actualBorelBaseChangeMap_isOpenMap G P E X f)

theorem actualBorelBaseChangeHomeo_mk (p : PrincipalPullback G P X f) (e : E) :
    (actualBorelBaseChangeHomeo G P E X f
      (Quotient.mk (AddAction.orbitRel G (PrincipalPullback G P X f × E)) (p,e))).1 =
      (p.1.1,borelMk G P E (p.1.2,e)) :=
  rfl

theorem actualBorelBaseChangeHomeo_symm_mk (p : PrincipalPullback G P X f) (e : E) :
    (actualBorelBaseChangeHomeo G P E X f).symm
      ⟨(p.1.1,borelMk G P E (p.1.2,e)),p.property⟩ =
      Quotient.mk (AddAction.orbitRel G (PrincipalPullback G P X f × E)) (p,e) := by
  let q := Quotient.mk (AddAction.orbitRel G (PrincipalPullback G P X f × E)) (p,e)
  let H := actualBorelBaseChangeHomeo G P E X f
  have h : H q = ⟨(p.1.1,borelMk G P E (p.1.2,e)),p.property⟩ :=
    Subtype.ext (actualBorelBaseChangeHomeo_mk G P E X f p e)
  rw [← h,H.symm_apply_apply]

omit [TopologicalSpace P] [TopologicalSpace E] [TopologicalSpace X]
  [TopologicalSpace G] [ContinuousVAdd G P] [ContinuousVAdd G E] in
def pulledBorelProjection : PullbackDiagonalQuotient G P E X f → X :=
  Quotient.lift (fun z : PrincipalPullback G P X f × E => z.1.1.1) (by
    intro z w h
    obtain ⟨g,hg⟩ := AddAction.mem_orbit_iff.mp (AddAction.orbitRel_apply.mp h)
    exact (congrArg (fun v : PrincipalPullback G P X f × E => v.1.1.1) hg).symm)

theorem actualBorelBaseChangeHomeo_over_base (q : PullbackDiagonalQuotient G P E X f) :
    (actualBorelBaseChangeHomeo G P E X f q).1.1 = pulledBorelProjection G P E X f q := by
  induction q using Quotient.inductionOn with
  | _ z => rfl

#print axioms actualRawBorelBaseChange_eq_iff
#print axioms actualRawBorelBaseChange_isOpenQuotientMap
#print axioms actualBorelBaseChangeHomeo
#print axioms actualBorelBaseChangeHomeo_mk
#print axioms actualBorelBaseChangeHomeo_symm_mk
#print axioms actualBorelBaseChangeHomeo_over_base

end CannasHarness.Smooth.HW23ActualBorelBaseChange
