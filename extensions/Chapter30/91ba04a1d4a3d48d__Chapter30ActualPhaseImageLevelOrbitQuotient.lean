import CannasHarness.Chapter30ActualSameFiberQuotientHomeomorph

/-! Compare two genuine quotient topologies via the same phase
product. The true open cover gives the exact finite deck fibers;
the original left action identifies phase points with unit
representatives, and the finite action accounts for precisely
the remaining slice orbits. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
noncomputable section
open Set Function Topology
namespace CannasHarness.Smooth.Ch30ActualLiteralImageLevelOrbitQuotient
open Ch30ActualSliceLevelAtlas Ch30FiniteCoverVolume Ch30ActualFiniteLevelSliceAction

abbrev ActualNativeOrbitQuotient (G X : Type*) [Group G] [MulAction G X] :=
  Quotient (MulAction.orbitRel G X)

def actualNativeOrbitClass {G X : Type*} [Group G] [MulAction G X]
    (x : X) : ActualNativeOrbitQuotient G X :=
  Quotient.mk _ x

theorem actual_native_orbit_class_eq_iff {G X : Type*} [Group G] [MulAction G X] (x y : X) :
    actualNativeOrbitClass (G:=G) x=actualNativeOrbitClass (G:=G) y ↔ x∈MulAction.orbit G y :=
  ⟨@Quotient.exact X (MulAction.orbitRel G X) x y,
    @Quotient.sound X (MulAction.orbitRel G X) x y⟩

section Anchor
variable {G L N : Type*} [Group G] [MulAction G N]
  (H : Subgroup G) [MulAction H L] (r : G×L→N)
  (hEq : ∀ (g : G) (p : G×L),r (g*p.1,p.2)=g•r p)

include hEq in
private theorem actual_phase_anchor_eq (g : G) (x : L) :
    r (g,x)=g•r (1,x) := by
  simpa only [mul_one] using hEq g ((1:G),x)

include hEq in
theorem actual_phase_anchor_orbits_iff
    (hDeck : letI d := actualDiagonalSliceAction (S:=L) H
      letI : SMul H (G×L) := d.toSMul
      ∀ p t : G×L,r p=r t ↔ p∈MulAction.orbit H t) (x y : L) :
    r (1,x)∈MulAction.orbit G (r (1,y)) ↔ x∈MulAction.orbit H y := by
  letI d := actualDiagonalSliceAction (S:=L) H
  letI : SMul H (G×L) := d.toSMul
  constructor
  · intro h
    obtain ⟨g,hg⟩ := MulAction.mem_orbit_iff.mp h
    have he : r (1,x)=r (g,y) := hg.symm.trans (actual_phase_anchor_eq r hEq g y).symm
    obtain ⟨a,ha⟩ := MulAction.mem_orbit_iff.mp ((hDeck (1,x) (g,y)).mp he)
    exact ⟨a,congrArg Prod.snd ha⟩
  · intro h
    obtain ⟨a,ha⟩ := MulAction.mem_orbit_iff.mp h
    have he : a•((a:G),y)=((1:G),x) := Prod.ext (mul_inv_cancel (a:G)) ha
    have hr := (hDeck (1,x) ((a:G),y)).mpr ⟨a,he⟩
    exact ⟨(a:G),(actual_phase_anchor_eq r hEq (a:G) y).symm.trans hr.symm⟩

variable [TopologicalSpace G] [TopologicalSpace L] [TopologicalSpace N]

include hEq in
theorem actual_phase_orbit_quotient_homeomorph
    (hr : IsQuotientMap r)
    (hDeck : letI d := actualDiagonalSliceAction (S:=L) H
      letI : SMul H (G×L) := d.toSMul
      ∀ p t : G×L,r p=r t ↔ p∈MulAction.orbit H t) :
    ∃ e : ActualNativeOrbitQuotient G N ≃ₜ ActualNativeOrbitQuotient H L,
      (∀ p : G×L,e (actualNativeOrbitClass (G:=G) (r p))=actualNativeOrbitClass (G:=H) p.2) ∧
      ∀ x : L,e.symm (actualNativeOrbitClass (G:=H) x)=actualNativeOrbitClass (G:=G) (r (1,x)) := by
  let pG : N→ActualNativeOrbitQuotient G N := actualNativeOrbitClass (G:=G)
  let pH : L→ActualNativeOrbitQuotient H L := actualNativeOrbitClass (G:=H)
  let P : G×L→ActualNativeOrbitQuotient G N := pG∘r
  let Q : G×L→ActualNativeOrbitQuotient H L := pH∘Prod.snd
  have hG : IsQuotientMap pG := isQuotientMap_quotient_mk'
  have hH : IsQuotientMap pH := isQuotientMap_quotient_mk'
  have hS : IsQuotientMap (Prod.snd : G×L→L) :=
    IsQuotientMap.of_inverse (continuous_const.prodMk continuous_id : Continuous (fun x : L=>((1:G),x)))
      continuous_snd (fun _=>rfl)
  have hP : IsQuotientMap P := hG.comp hr
  have hQ : IsQuotientMap Q := hH.comp hS
  have ha (p : G×L) : P p=P (1,p.2) :=
    (actual_native_orbit_class_eq_iff (G:=G) _ _).mpr
      ⟨p.1,(actual_phase_anchor_eq r hEq p.1 p.2).symm⟩
  have hSame (p t : G×L) : P p=P t ↔ Q p=Q t := by
    rw [ha p,ha t]
    exact (actual_native_orbit_class_eq_iff (G:=G) _ _).trans
      ((actual_phase_anchor_orbits_iff H r hEq hDeck p.2 t.2).trans
        (actual_native_orbit_class_eq_iff (G:=H) _ _).symm)
  obtain ⟨e,hF,hB⟩ := actual_same_fiber_quotient_homeomorph P Q hP hQ hSame
  exact ⟨e,hF,fun x=>hB ((1:G),x)⟩
end Anchor

variable {G X Z V : Type*} [Group G] [MulAction G Z]
  [TopologicalSpace G] [TopologicalSpace X] [TopologicalSpace Z]

def ActualFinitePhaseMomentOrbitQuotientComparison
    (H : Subgroup G) [MulAction H X]
    (q : G×X→Z) (ν : Z→V) (m : X→V) (hFact : ν∘q=m∘(Prod.snd : G×X→X)) (c : V) : Prop :=
  ∃ (hν : ∀ (g : G) z,ν (g•z)=ν z) (hm : ∀ (h : H) x,m (h•x)=m x),
    letI := actualNativeFixedLevelMulAction ν c hν
    letI := actualNativeFixedLevelMulAction m c hm
    letI d := actualDiagonalSliceAction (S:=ActualNativeFixedLevel m c) H
    letI : SMul H (G×ActualNativeFixedLevel m c) := d.toSMul
    let r := actualPhaseMomentLevelProjection q ν m hFact c
    IsCoveringMap r ∧ IsOpenQuotientMap r ∧
      (∀ p t : G×ActualNativeFixedLevel m c,r p=r t ↔ p∈MulAction.orbit H t) ∧
      ∃ e : ActualNativeOrbitQuotient G (ActualNativeFixedLevel ν c) ≃ₜ
            ActualNativeOrbitQuotient H (ActualNativeFixedLevel m c),
        (∀ p : G×ActualNativeFixedLevel m c,
          e (actualNativeOrbitClass (G:=G) (r p))=actualNativeOrbitClass (G:=H) p.2) ∧
        ∀ x : ActualNativeFixedLevel m c,
          e.symm (actualNativeOrbitClass (G:=H) x)=actualNativeOrbitClass (G:=G) (r (1,x))

theorem actual_finite_phase_moment_orbit_quotient_comparison
    (H : Subgroup G) [MulAction H X]
    (q : G×X→Z) (ν : Z→V) (m : X→V) (hFact : ν∘q=m∘(Prod.snd : G×X→X))
    (hEq : ∀ (g : G) (p : G×X),q (g*p.1,p.2)=g•q p)
    (hν : ∀ (g : G) z,ν (g•z)=ν z)
    (hC : letI := actualDiagonalSliceAction (S:=X) H; IsQuotientCoveringMap q H) (c : V) :
    ActualFinitePhaseMomentOrbitQuotientComparison H q ν m hFact c := by
  letI := actualDiagonalSliceAction (S:=X) H
  have hm := actual_original_slice_moment_invariant_from_covering q ν m hFact H hC
  letI := actualNativeFixedLevelMulAction ν c hν
  letI := actualNativeFixedLevelMulAction m c hm
  letI d := actualDiagonalSliceAction (S:=ActualNativeFixedLevel m c) H
  letI : SMul H (G×ActualNativeFixedLevel m c) := d.toSMul
  let r := actualPhaseMomentLevelProjection q ν m hFact c
  have hCov : IsCoveringMap r := actual_phase_moment_level_projection_isCoveringMap q ν m hFact c hC.isCoveringMap
  have hOpen : IsOpenQuotientMap r :=
    actual_phase_moment_level_projection_isOpenQuotientMap q ν m hFact c hC.isCoveringMap hC.surjective
  have hFib := actual_restricted_phase_level_projection_deck_fibers q ν m hFact H c hm hC
  have hG := actual_restricted_phase_level_projection_G_equivariant q ν m hFact hEq c hν
  have hQuot : IsQuotientMap r :=
    hCov.isQuotientMap (actual_phase_moment_level_projection_surjective q ν m hFact c hC.surjective)
  exact ⟨hν,hm,hCov,hOpen,hFib,actual_phase_orbit_quotient_homeomorph H r hG hQuot hFib⟩

#print axioms actual_phase_anchor_orbits_iff
#print axioms actual_phase_orbit_quotient_homeomorph
#print axioms actual_finite_phase_moment_orbit_quotient_comparison
end CannasHarness.Smooth.Ch30ActualLiteralImageLevelOrbitQuotient
