import CannasHarness.HW23ActualPrincipalOpenBorel

/-! The overlap of two genuine principal open charts on the same diagonal
Borel quotient. Working on a common subset includes the literal double and
triple intersections, without changing the underlying orbit representatives. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
noncomputable section
open Set Function Topology

namespace CannasHarness.Smooth.HW23ActualBorelOverlap

open CannasHarness.Smooth.HW23ActualLocalBorel

variable (G P : Type*) [AddGroup G] [AddAction G P] [TopologicalSpace G]
  [TopologicalSpace P]
variable {S U V W : Set (OrbitSpace G P)}

private def baseIn (h : S ⊆ U) (b : S) : U := ⟨b.1,h b.property⟩

private def pointIn (h : S ⊆ U) (p : PrincipalRegion G P S) :
    PrincipalRegion G P U :=
  ⟨p.1,h p.property⟩

/-- Zero phase in the given actual principal chart, regarded as a point
over the chosen common subset. -/
def commonPrincipalCenter (C : PrincipalOpenCoordinates G P U)
    (h : S ⊆ U) (b : S) : PrincipalRegion G P S :=
  let p := C.coordinates.symm (baseIn G P h b,0)
  ⟨p.1,by
    have he := congrArg Subtype.val (C.over_base p)
    have hc : (C.coordinates p).1 = baseIn G P h b :=
      congrArg Prod.fst (C.coordinates.apply_symm_apply (baseIn G P h b,0))
    rw [hc] at he
    change b.1 = orbitMk G P p at he
    rw [← he]
    exact b.property⟩

theorem commonPrincipalCenter_over_base (C : PrincipalOpenCoordinates G P U)
    (h : S ⊆ U) (b : S) :
    orbitMk G P (commonPrincipalCenter G P C h b) = b.1 := by
  let p := C.coordinates.symm (baseIn G P h b,0)
  have hc : (C.coordinates p).1 = baseIn G P h b :=
    congrArg Prod.fst (C.coordinates.apply_symm_apply (baseIn G P h b,0))
  exact congrArg Subtype.val ((C.over_base p).symm.trans hc)

theorem commonPrincipalCenter_continuous (C : PrincipalOpenCoordinates G P U)
    (h : S ⊆ U) : Continuous (commonPrincipalCenter G P C h) := by
  have hb : Continuous (baseIn G P h) := continuous_subtype_val.subtype_mk _
  exact (((C.coordinates.symm.continuous.comp
    (hb.prodMk (continuous_const : Continuous (fun _ : S => (0 : G))))).subtype_val)).subtype_mk _

variable (C : PrincipalOpenCoordinates G P U) (D : PrincipalOpenCoordinates G P V)
  (F : PrincipalOpenCoordinates G P W) (hu : S ⊆ U) (hv : S ⊆ V) (hw : S ⊆ W)

/-- In the second true chart, the first chart's center has this actual
phase. The sign in Borel fiber coordinates is its additive inverse. -/
def actualPrincipalOverlapPhase (b : S) : G :=
  (D.coordinates (pointIn G P hv (commonPrincipalCenter G P C hu b))).2

theorem actualPrincipalOverlapPhase_continuous :
    Continuous (actualPrincipalOverlapPhase G P C D hu hv) := by
  have hp : Continuous (pointIn G P hv) := continuous_subtype_val.subtype_mk _
  exact (D.coordinates.continuous.comp (hp.comp
    (commonPrincipalCenter_continuous G P C hu))).snd

private theorem commonCenter_coordinates (b : S) :
    D.coordinates (pointIn G P hv (commonPrincipalCenter G P C hu b)) =
      (baseIn G P hv b,actualPrincipalOverlapPhase G P C D hu hv b) := by
  apply Prod.ext
  · rw [D.over_base]
    apply Subtype.ext
    exact commonPrincipalCenter_over_base G P C hu b
  · rfl

theorem actualPrincipalOverlapPhase_self (b : S) :
    actualPrincipalOverlapPhase G P C C hu hu b = 0 := by
  have ht : pointIn G P hu (commonPrincipalCenter G P C hu b) =
      C.coordinates.symm (baseIn G P hu b,0) := Subtype.ext rfl
  unfold actualPrincipalOverlapPhase
  rw [ht,C.coordinates.apply_symm_apply]

/-- Equality of actual principal points, not just of their orbit classes. -/
theorem actualPrincipalOverlapPhase_transports_center (b : S) :
    regionVAdd G P S (actualPrincipalOverlapPhase G P C D hu hv b)
      (commonPrincipalCenter G P D hv b) = commonPrincipalCenter G P C hu b := by
  apply Subtype.ext
  let p := commonPrincipalCenter G P D hv b
  let a := actualPrincipalOverlapPhase G P C D hu hv b
  have hr : pointIn G P hv (regionVAdd G P S a p) =
      regionVAdd G P V a (pointIn G P hv p) := Subtype.ext rfl
  have hp : pointIn G P hv p = D.coordinates.symm (baseIn G P hv b,0) := Subtype.ext rfl
  have h := D.coordinates.injective (show D.coordinates (pointIn G P hv
        (regionVAdd G P S a p)) =
      D.coordinates (pointIn G P hv (commonPrincipalCenter G P C hu b)) from by
    rw [hr,D.phase_action,hp,D.coordinates.apply_symm_apply,add_zero,
      commonCenter_coordinates G P C D hu hv b])
  exact congrArg (fun q : PrincipalRegion G P V => q.1) h

/-- Native cocycle on any common base subset, so in particular on every
point of the genuine triple overlap. The order is explicit. -/
theorem actualPrincipalOverlapPhase_cocycle (b : S) :
    actualPrincipalOverlapPhase G P C F hu hw b =
      actualPrincipalOverlapPhase G P C D hu hv b +
        actualPrincipalOverlapPhase G P D F hv hw b := by
  have ht := actualPrincipalOverlapPhase_transports_center G P C D hu hv b
  let a := actualPrincipalOverlapPhase G P C D hu hv b
  let p := commonPrincipalCenter G P D hv b
  have hr : pointIn G P hw (regionVAdd G P S a p) =
      regionVAdd G P W a (pointIn G P hw p) := Subtype.ext rfl
  calc
    actualPrincipalOverlapPhase G P C F hu hw b =
      (F.coordinates (pointIn G P hw (regionVAdd G P S a p))).2 :=
        congrArg (fun q => (F.coordinates (pointIn G P hw q)).2) ht.symm
    _ = a + actualPrincipalOverlapPhase G P D F hv hw b := by
      rw [hr,F.phase_action]
      rfl

theorem actualPrincipalOverlapPhase_reverse (b : S) :
    actualPrincipalOverlapPhase G P D C hv hu b =
      -actualPrincipalOverlapPhase G P C D hu hv b := by
  have h := (actualPrincipalOverlapPhase_cocycle G P C D C hu hv hu b).symm.trans
    (actualPrincipalOverlapPhase_self G P C hu b)
  calc
    actualPrincipalOverlapPhase G P D C hv hu b =
        -actualPrincipalOverlapPhase G P C D hu hv b +
          (actualPrincipalOverlapPhase G P C D hu hv b +
            actualPrincipalOverlapPhase G P D C hv hu b) := by
              rw [← add_assoc,neg_add_cancel,zero_add]
    _ = _ := by rw [h,add_zero]

variable (E : Type*) [AddAction G E] [TopologicalSpace E]
  [IsTopologicalAddGroup G] [ContinuousVAdd G E]

/-- Genuine continuous fiber transport on the common product, with the
inverse obtained by switching the order of the principal charts. -/
def actualBorelOverlapHomeo : S × E ≃ₜ S × E where
  toFun z := (z.1,-actualPrincipalOverlapPhase G P C D hu hv z.1 +ᵥ z.2)
  invFun z := (z.1,-actualPrincipalOverlapPhase G P D C hv hu z.1 +ᵥ z.2)
  left_inv z := by
    apply Prod.ext
    · rfl
    · change -actualPrincipalOverlapPhase G P D C hv hu z.1 +ᵥ
        (-actualPrincipalOverlapPhase G P C D hu hv z.1 +ᵥ z.2) = z.2
      rw [actualPrincipalOverlapPhase_reverse G P C D hu hv z.1,neg_neg,
        ← add_vadd,add_neg_cancel,zero_vadd]
  right_inv z := by
    apply Prod.ext
    · rfl
    · change -actualPrincipalOverlapPhase G P C D hu hv z.1 +ᵥ
        (-actualPrincipalOverlapPhase G P D C hv hu z.1 +ᵥ z.2) = z.2
      rw [actualPrincipalOverlapPhase_reverse G P C D hu hv z.1,neg_neg,
        ← add_vadd,neg_add_cancel,zero_vadd]
  continuous_toFun := continuous_fst.prodMk
    (((actualPrincipalOverlapPhase_continuous G P C D hu hv).comp continuous_fst).neg.vadd
      continuous_snd)
  continuous_invFun := continuous_fst.prodMk
    (((actualPrincipalOverlapPhase_continuous G P D C hv hu).comp continuous_fst).neg.vadd
      continuous_snd)

theorem actualBorelOverlapHomeo_apply (z : S × E) :
    actualBorelOverlapHomeo G P C D hu hv E z =
      (z.1,-actualPrincipalOverlapPhase G P C D hu hv z.1 +ᵥ z.2) :=
  rfl

theorem actualBorelOverlapHomeo_self :
    actualBorelOverlapHomeo G P C C hu hu E = Homeomorph.refl (S × E) := by
  ext z : 1
  change ((z.1,-actualPrincipalOverlapPhase G P C C hu hu z.1 +ᵥ z.2) : S × E) = z
  rw [actualPrincipalOverlapPhase_self,neg_zero,zero_vadd]

theorem actualBorelOverlapHomeo_cocycle :
    (actualBorelOverlapHomeo G P C D hu hv E).trans
      (actualBorelOverlapHomeo G P D F hv hw E) =
        actualBorelOverlapHomeo G P C F hu hw E := by
  ext z : 1
  change ((z.1,-actualPrincipalOverlapPhase G P D F hv hw z.1 +ᵥ
      (-actualPrincipalOverlapPhase G P C D hu hv z.1 +ᵥ z.2)) : S × E) =
    (z.1,-actualPrincipalOverlapPhase G P C F hu hw z.1 +ᵥ z.2)
  rw [actualPrincipalOverlapPhase_cocycle G P C D F hu hv hw z.1,
    neg_add_rev,add_vadd]

omit [IsTopologicalAddGroup G] [ContinuousVAdd G E] in
/-- Restrict the very same actual Borel class to one of the two charts. -/
def borelClassIn (h : S ⊆ U) (q : BorelRegion G P E S) :
    BorelRegion G P E U :=
  ⟨q.1,h q.property⟩

omit [IsTopologicalAddGroup G] [ContinuousVAdd G E] in
/-- Pair over a common base point, embedded into an actual principal chart's
base-product without changing the fiber coordinate. -/
def overlapPairIn (h : S ⊆ U) (z : S × E) : U × E :=
  (baseIn G P h z.1,z.2)

omit [IsTopologicalAddGroup G] [ContinuousVAdd G E] in
def commonBorelBase (q : BorelRegion G P E S) : S :=
  ⟨borelProjection G P E q,q.property⟩

variable [ContinuousVAdd G P]

private def centeredBorelClass (z : S × E) : BorelRegion G P E S :=
  let p := commonPrincipalCenter G P C hu z.1
  restrictedBorelMk G P E S ⟨(p.1,z.2),p.property⟩

private theorem centeredBorelClass_in_chart (z : S × E) :
    borelClassIn G P E hu (centeredBorelClass G P C hu E z) =
      (actualLocalBorelHomeo G P E C).symm (overlapPairIn G P E hu z) := by
  apply Subtype.ext
  exact (actualLocalBorelHomeo_symm_center G P E C (baseIn G P hu z.1) z.2).symm

/-- The actual chart change is exactly this fiber transport on every
overlap class. Both inputs to the earlier homeomorphisms are restrictions
of the same native product orbit quotient class. -/
theorem actualBorelOverlapHomeo_compares_quotient (q : BorelRegion G P E S) :
    actualLocalBorelHomeo G P E D (borelClassIn G P E hv q) =
      overlapPairIn G P E hv (actualBorelOverlapHomeo G P C D hu hv E
        (commonBorelBase G P E q,
          (actualLocalBorelHomeo G P E C (borelClassIn G P E hu q)).2)) := by
  let z : S × E := (commonBorelBase G P E q,
    (actualLocalBorelHomeo G P E C (borelClassIn G P E hu q)).2)
  have hz : actualLocalBorelHomeo G P E C (borelClassIn G P E hu q) =
      overlapPairIn G P E hu z := by
    apply Prod.ext
    · exact actualLocalBorelHomeo_over_base G P E C _
    · rfl
  have hq : q = centeredBorelClass G P C hu E z := by
    have h := congrArg (actualLocalBorelHomeo G P E C).symm hz
    rw [Homeomorph.symm_apply_apply,← centeredBorelClass_in_chart G P C hu E z] at h
    exact Subtype.ext (congrArg (fun x : BorelRegion G P E U => x.1) h)
  change actualLocalBorelHomeo G P E D (borelClassIn G P E hv q) =
    overlapPairIn G P E hv (actualBorelOverlapHomeo G P C D hu hv E z)
  rw [hq]
  let p := pointIn G P hv (commonPrincipalCenter G P C hu z.1)
  change actualLocalBorelHomeo G P E D (restrictedBorelMk G P E V
    ⟨(p.1,z.2),p.property⟩) =
      overlapPairIn G P E hv (actualBorelOverlapHomeo G P C D hu hv E z)
  rw [actualLocalBorelHomeo_mk]
  change ((D.coordinates (pointIn G P hv (commonPrincipalCenter G P C hu z.1))).1,
      -(D.coordinates (pointIn G P hv (commonPrincipalCenter G P C hu z.1))).2 +ᵥ z.2) = _
  rw [commonCenter_coordinates G P C D hu hv z.1]
  rfl

#print axioms actualPrincipalOverlapPhase_continuous
#print axioms actualPrincipalOverlapPhase_transports_center
#print axioms actualPrincipalOverlapPhase_cocycle
#print axioms actualBorelOverlapHomeo_cocycle
#print axioms actualBorelOverlapHomeo_compares_quotient

end CannasHarness.Smooth.HW23ActualBorelOverlap
