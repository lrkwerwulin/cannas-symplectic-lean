import CannasHarness.CodexAIGCChapter29NativeHirzebruchOneTopology
import CannasHarness.CodexAIGCChapter25NativeHopfAffine

/-! The actual incidence blowdown. Over [0:0:1] its fiber is a
genuine projective line; off the center the first projection is a
homeomorphism, with inverse given by the direction [x:y]. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

open Set Topology
open CannasHarness.Smooth.Ch25Hopf

namespace CannasHarness.Delzant.Ch29Hirzebruch

attribute [local instance] hopfProjectiveTopology
local notation "P₂" => HopfProjective 2
local notation "P₁" => HopfProjective 1

private def hirzOnePoleVec : HopfCoords 2 := ![0,0,1]
private theorem hirzOnePoleVec_ne : hirzOnePoleVec ≠ 0 := by
  intro h
  have H : (1:ℂ) = 0 := congrFun h (2 : Fin 3)
  exact one_ne_zero H

def hirzOneCenter : P₂ := Projectivization.mk ℂ hirzOnePoleVec hirzOnePoleVec_ne

def hirzOneBlowdown (p : HirzOneIncidence) : P₂ := p.val.1

theorem hirzOneBlowdown_continuous : Continuous hirzOneBlowdown :=
  continuous_fst.comp continuous_subtype_val

def hirzOneTrunc (x : HopfCoords 2) : HopfCoords 1 := ![x 0,x 1]

theorem hirzOneTrunc_eq_zero_iff (x : HopfCoords 2) :
    hirzOneTrunc x = 0 ↔ x 0 = 0 ∧ x 1 = 0 := by
  constructor
  · intro h
    exact ⟨congrFun h (0 : Fin 2),congrFun h (1 : Fin 2)⟩
  · rintro ⟨h₀,h₁⟩
    funext i
    fin_cases i <;> assumption

theorem hirzOne_mk_eq_center_iff (x : HopfCoords 2) (hx : x ≠ 0) :
    Projectivization.mk ℂ x hx = hirzOneCenter ↔ hirzOneTrunc x = 0 := by
  rw [hirzOneCenter,Projectivization.mk_eq_mk_iff',hirzOneTrunc_eq_zero_iff]
  constructor
  · rintro ⟨a,h⟩
    have h₀ : a*0 = x 0 := congrFun h (0 : Fin 3)
    have h₁ : a*0 = x 1 := congrFun h (1 : Fin 3)
    exact ⟨(mul_zero a).symm.trans h₀ |>.symm,(mul_zero a).symm.trans h₁ |>.symm⟩
  · rintro ⟨h₀,h₁⟩
    refine ⟨x 2,funext fun j ↦ ?_⟩
    fin_cases j
    · change x 2*0 = x 0
      rw [h₀,mul_zero]
    · change x 2*0 = x 1
      rw [h₁,mul_zero]
    · exact mul_one _

/-- Truncation is invariant under the projective representative in
the expected sense: away from the center it is a projective direction. -/
def hirzOneDirection (p : P₂) : P₁ :=
  if h : hirzOneTrunc p.rep ≠ 0 then Projectivization.mk ℂ _ h
  else Projectivization.mk ℂ ![1,0] (by
    intro e
    exact one_ne_zero (congrFun e (0 : Fin 2)))

theorem hirzOneDirection_mk (x : HopfCoords 2) (hx : x ≠ 0)
    (ht : hirzOneTrunc x ≠ 0) :
    hirzOneDirection (Projectivization.mk ℂ x hx) = Projectivization.mk ℂ _ ht := by
  obtain ⟨a,ha⟩ := Projectivization.exists_smul_eq_mk_rep ℂ x hx
  have H : (a:ℂ) • hirzOneTrunc x = hirzOneTrunc (Projectivization.mk ℂ x hx).rep := by
    rw [← ha]
    funext j
    fin_cases j <;> rfl
  have hs : hirzOneTrunc (Projectivization.mk ℂ x hx).rep ≠ 0 := by
    rw [← H]
    exact smul_ne_zero a.ne_zero ht
  unfold hirzOneDirection
  rw [dif_pos hs]
  exact (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).2 ⟨(a:ℂ),H⟩

theorem hirzOneDirection_continuousOn :
    ContinuousOn hirzOneDirection {p : P₂ | p ≠ hirzOneCenter} := by
  haveI : T2Space P₂ := hirzOneHopfProjective_t2 2
  let S : Set P₂ := {p | p ≠ hirzOneCenter}
  have hs : IsOpen S := isOpen_compl_iff.mpr isClosed_singleton
  let m : HopfRaw 2 → P₂ := Projectivization.mk' ℂ
  rw [(show ContinuousOn hirzOneDirection S ↔ ContinuousOn (hirzOneDirection ∘ m) (m ⁻¹' S) from
    (hopfRaw_isQuotientMap 2).continuousOn_isOpen_iff hs)]
  let f : m ⁻¹' S → HopfRaw 1 := fun x ↦ ⟨hirzOneTrunc x.val.val,fun h ↦
    x.property ((hirzOne_mk_eq_center_iff _ _).2 h)⟩
  have hf : Continuous f := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro j
    fin_cases j
    · exact (continuous_apply (0 : Fin 3)).comp (continuous_subtype_val.comp continuous_subtype_val)
    · exact (continuous_apply (1 : Fin 3)).comp (continuous_subtype_val.comp continuous_subtype_val)
  apply continuousOn_iff_continuous_restrict.mpr
  apply ((hopfRaw_isQuotientMap 1).continuous.comp hf).congr
  intro x
  exact (hirzOneDirection_mk x.val.val x.val.property (f x).property).symm

theorem hirzOneIncidence_over_ne_center (p : HirzOneIncidence)
    (h : hirzOneBlowdown p ≠ hirzOneCenter) :
    p.val.2 = hirzOneDirection (hirzOneBlowdown p) := by
  classical
  let x := p.val.1.rep
  let v := p.val.2.rep
  have ht : hirzOneTrunc x ≠ 0 := fun ht ↦
    h (p.val.1.mk_rep.symm.trans ((hirzOne_mk_eq_center_iff _ _).2 ht))
  have he : x 0 * v 1 = x 1 * v 0 := p.property
  have hDir : hirzOneDirection p.val.1 = Projectivization.mk ℂ _ ht := by
    rw [← p.val.1.mk_rep]
    exact hirzOneDirection_mk _ _ ht
  change p.val.2 = hirzOneDirection p.val.1
  rw [hDir]
  calc
    p.val.2 = Projectivization.mk ℂ v p.val.2.rep_nonzero := p.val.2.mk_rep.symm
    _ = Projectivization.mk ℂ _ ht := by
      symm
      apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).2
      have hv : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
        by_contra! H
        exact p.val.2.rep_nonzero (funext fun j ↦ by
          fin_cases j
          · exact H.1
          · exact H.2)
      rcases hv with h₀ | h₁
      · refine ⟨x 0 / v 0,funext fun j ↦ ?_⟩
        fin_cases j
        · exact div_mul_cancel₀ _ h₀
        · change x 0 / v 0 * v 1 = x 1
          apply mul_right_cancel₀ h₀
          rw [mul_right_comm,div_mul_cancel₀ _ h₀,he]
      · refine ⟨x 1 / v 1,funext fun j ↦ ?_⟩
        fin_cases j
        · change x 1 / v 1 * v 0 = x 0
          apply mul_right_cancel₀ h₁
          rw [mul_right_comm,div_mul_cancel₀ _ h₁,he]
        · exact div_mul_cancel₀ _ h₁

theorem hirzOneDirection_incidence (p : P₂) (h : p ≠ hirzOneCenter) :
    hirzOneIncidence (p,hirzOneDirection p) := by
  apply Projectivization.ind
    (P := fun p : P₂ ↦ ∀ (_ : p ≠ hirzOneCenter),
      hirzOneIncidence (p,hirzOneDirection p)) ?_ p h
  intro x hx hp
  have ht : hirzOneTrunc x ≠ 0 := fun he ↦ hp ((hirzOne_mk_eq_center_iff x hx).2 he)
  rw [hirzOneDirection_mk x hx ht]
  apply (hirzOneIncidence_mk_iff _ _ _ _).2
  exact mul_comm _ _

/-- Blowdown is invertible on the complement of the center, with a
continuous inverse in the projective subspace topology. -/
def hirzOneBlowdownOffCenter :
    {p : HirzOneIncidence // hirzOneBlowdown p ≠ hirzOneCenter} ≃ₜ
      {p : P₂ // p ≠ hirzOneCenter} where
  toFun p := ⟨hirzOneBlowdown p.val,p.property⟩
  invFun q := ⟨⟨(q.val,hirzOneDirection q.val),hirzOneDirection_incidence q.val q.property⟩,q.property⟩
  left_inv p := by
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext rfl (hirzOneIncidence_over_ne_center p.val p.property).symm
  right_inv _ := rfl
  continuous_toFun := (hirzOneBlowdown_continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((continuous_subtype_val.prodMk hirzOneDirection_continuousOn.restrict).subtype_mk _).subtype_mk _

theorem hirzOneCenter_incidence (p : P₁) :
    hirzOneIncidence (hirzOneCenter,p) := by
  rw [← p.mk_rep]
  exact (hirzOneIncidence_mk_iff _ _ _ _).2 (by
    change (0:ℂ)*_ = (0:ℂ)*_
    rw [zero_mul,zero_mul])

/-- The full exceptional fiber, not just a parametrized subset. -/
def hirzOneExceptionalFiber :
    {p : HirzOneIncidence // hirzOneBlowdown p = hirzOneCenter} ≃ₜ P₁ where
  toFun p := p.val.val.2
  invFun p := ⟨⟨(hirzOneCenter,p),hirzOneCenter_incidence p⟩,rfl⟩
  left_inv p := by
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext p.property.symm rfl
  right_inv _ := rfl
  continuous_toFun := continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)
  continuous_invFun := ((continuous_const.prodMk continuous_id).subtype_mk _).subtype_mk _

end CannasHarness.Delzant.Ch29Hirzebruch
