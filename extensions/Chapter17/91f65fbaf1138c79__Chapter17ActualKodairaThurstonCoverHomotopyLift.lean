import CannasHarness.Chapter17ActualKodairaThurstonCoverPathLift
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.LocallyConstant.Basic

/-! Homotopy lifting for the actual quotient, not a given lift. A common
finite time subdivision works near each parameter by the compact tube
lemma; each local lift is glued from the verified real covering windows. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000

noncomputable section
open Set Function Topology
open scoped unitInterval

namespace CannasHarness.Ch17ActualKodairaThurston

theorem ktCoverLift_on_parameter_neighborhood {A : Type*} [TopologicalSpace A]
    (p : A × I → ActualKTQuotient) (hp : Continuous p) (z₀ : A → Phase)
    (hz₀ : Continuous z₀) (h₀ : ∀ a, ktProjection (z₀ a) = p (a,0)) (a₀ : A) :
    ∃ V : Set A, IsOpen V ∧ a₀ ∈ V ∧ ∃ G : V × I → Phase, Continuous G ∧
      (∀ a : V, G (a,0) = z₀ a) ∧ ∀ (a : V) (r : I), ktProjection (G (a,r)) = p (a,r) := by
  obtain ⟨t,N,ht₀,htN,ht,hsub⟩ := ktActualCoverPath_subdivision (fun r => p (a₀,r))
    (hp.comp (continuous_const.prodMk continuous_id))
  have exWin (n : Fin N) : ∃ W : KTActualCoverWindow,
      ∀ r ∈ Icc (t n.val) (t (n.val+1)), p (a₀,r) ∈ W.region := hsub n.val n.isLt
  choose W hW using exWin
  have tubes (n : Fin N) : ∃ V : Set A, IsOpen V ∧ a₀ ∈ V ∧
      ∀ a ∈ V, ∀ r ∈ Icc (t n.val) (t (n.val+1)), p (a,r) ∈ (W n).region := by
    have hprod : ({a₀} : Set A) ×ˢ Icc (t n.val) (t (n.val+1)) ⊆ p ⁻¹' (W n).region := by
      rintro ⟨a,r⟩ ⟨ha,hr⟩
      have he : a = a₀ := ha
      subst a
      exact hW n r hr
    have hJ : IsCompact (Icc (t n.val) (t (n.val+1))) := isClosed_Icc.isCompact
    obtain ⟨V,T,hVo,_,hVa,hT,hVT⟩ := generalized_tube_lemma isCompact_singleton hJ
      ((W n).open_region.preimage hp) hprod
    exact ⟨V,hVo,hVa rfl,fun a ha r hr => hVT ⟨ha,hT hr⟩⟩
  choose Vᵢ hVᵢ hmemᵢ htube using tubes
  let V := ⋂ n : Fin N, Vᵢ n
  have hV : IsOpen V := isOpen_iInter_of_finite hVᵢ
  have hVa : a₀ ∈ V := mem_iInter.2 hmemᵢ
  let pV (v : V×I) := p (v.1.val,v.2)
  have hpV : Continuous pV := hp.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  let zV (a : V) := z₀ a.val
  have hzV : Continuous zV := hz₀.comp continuous_subtype_val
  have hsubV (n : ℕ) (hn : n < N) : ∃ U : KTActualCoverWindow,
      ∀ a r, r ∈ Icc (t n) (t (n+1)) → pV (a,r) ∈ U.region := by
    let i : Fin N := ⟨n,hn⟩
    refine ⟨W i,fun a r hr => ?_⟩
    exact htube i a.val (mem_iInter.mp a.2 i) r hr
  obtain ⟨G,hG,hG₀,hGp⟩ := ktLiftThrough_of_subdivision pV hpV zV hzV
    (fun a => h₀ a.val) t N ht₀ htN ht hsubV
  exact ⟨V,hV,hVa,G,hG,hG₀,fun a r => hGp a r unitInterval.le_one'⟩

/-- True jointly continuous homotopy lifting on the literal covering,
with the prescribed entire lower edge and no assumed family of lifts. -/
theorem ktActualHomotopyLift_existsUnique {A : Type*} [TopologicalSpace A]
    (p : A × I → ActualKTQuotient) (hp : Continuous p) (z₀ : A → Phase)
    (hz₀ : Continuous z₀) (h₀ : ∀ a, ktProjection (z₀ a) = p (a,0)) :
    ∃! F : A × I → Phase, Continuous F ∧ (∀ a, F (a,0) = z₀ a) ∧
      ∀ a r, ktProjection (F (a,r)) = p (a,r) := by
  let line (a : A) : C(I,Phase) := ktActualPathLift (fun r => p (a,r))
    (hp.comp (continuous_const.prodMk continuous_id)) (z₀ a) (h₀ a)
  let L (v : A×I) := line v.1 v.2
  have hL₀ (a : A) : L (a,0) = z₀ a := ktActualPathLift_zero _ _ _ _
  have hLp (a : A) (r : I) : ktProjection (L (a,r)) = p (a,r) :=
    ktActualPathLift_projection _ _ _ _ _
  have hL : Continuous L := by
    apply continuous_iff_continuousAt.2
    rintro ⟨a,r⟩
    obtain ⟨V,hVo,haV,G,hG,hG₀,hGp⟩ := ktCoverLift_on_parameter_neighborhood p hp z₀ hz₀ h₀ a
    let U : Set (A×I) := Prod.fst ⁻¹' V
    have hU : IsOpen U := hVo.preimage continuous_fst
    let co (v : U) : V×I := (⟨v.val.1,v.2⟩,v.val.2)
    have hco : Continuous co :=
      ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
        (continuous_snd.comp continuous_subtype_val)
    have he (b : V) : (fun t => G (b,t)) = (fun t => L (b.val,t)) :=
      ktCoverPathLifts_eq (fun t => p (b.val,t)) _ _
        (hG.comp (continuous_const.prodMk continuous_id)) (line b.val).continuous
        (hGp b) (hLp b.val) ((hG₀ b).trans (hL₀ b.val).symm)
    have hEq : U.restrict L = G ∘ co := by
      funext v
      exact (congrFun (he (co v).1) (co v).2).symm
    have hLU : ContinuousOn L U := continuousOn_iff_continuous_restrict.2 (by
      rw [hEq]
      exact hG.comp hco)
    exact (hLU (a,r) haV).continuousAt (hU.mem_nhds haV)
  refine ⟨L,⟨hL,hL₀,hLp⟩,?_⟩
  rintro F ⟨hF,hF₀,hFp⟩
  funext v
  rcases v with ⟨a,r⟩
  exact congrFun (ktCoverPathLifts_eq (fun t => p (a,t)) _ _
    (hF.comp (continuous_const.prodMk continuous_id)) (line a).continuous
    (hFp a) (hLp a) ((hF₀ a).trans (hL₀ a).symm)) r

/-- A continuous upstairs endpoint family in one actual fiber is constant. -/
theorem ktCoverHomotopy_ends_constant (F : I × I → Phase) (hF : Continuous F)
    (q : ActualKTQuotient) (h : ∀ a, ktProjection (F (a,1)) = q) (a : I) :
    F (a,1) = F (0,1) := by
  let endpt (a : I) : (ktProjection ⁻¹' ({q} : Set ActualKTQuotient)) := ⟨F (a,1),h a⟩
  letI := ktProjection_actualFiber_discrete q
  have he : Continuous endpt := (hF.comp (continuous_id.prodMk continuous_const)).subtype_mk _
  have hl : IsLocallyConstant endpt := (IsLocallyConstant.iff_continuous endpt).2 he
  exact congrArg Subtype.val (hl.apply_eq_of_preconnectedSpace a 0)

/-- Endpoint invariance for an actual fixed-endpoint homotopy of two base
paths, with genuinely constructed lifting and no assumed upstairs homotopy. -/
theorem ktActualPathLift_endpoints_of_fixed_homotopy (p : I × I → ActualKTQuotient)
    (hp : Continuous p) (z₀ : Phase) (h₀ : ∀ a, ktProjection z₀ = p (a,0))
    (q : ActualKTQuotient) (h₁ : ∀ a, p (a,1) = q) (f g : I → Phase)
    (hf : Continuous f) (hg : Continuous g) (hf₀ : f 0 = z₀) (hg₀ : g 0 = z₀)
    (hfp : ∀ r, ktProjection (f r) = p (0,r)) (hgp : ∀ r, ktProjection (g r) = p (1,r)) :
    f 1 = g 1 := by
  obtain ⟨F,⟨hF,hF₀,hFp⟩,_⟩ := ktActualHomotopyLift_existsUnique p hp (fun _ => z₀) continuous_const h₀
  have f_eq : f = fun r => F (0,r) := ktCoverPathLifts_eq (fun r => p (0,r)) _ _ hf
    (hF.comp (continuous_const.prodMk continuous_id)) hfp (hFp 0) (hf₀.trans (hF₀ 0).symm)
  have g_eq : g = fun r => F (1,r) := ktCoverPathLifts_eq (fun r => p (1,r)) _ _ hg
    (hF.comp (continuous_const.prodMk continuous_id)) hgp (hFp 1) (hg₀.trans (hF₀ 1).symm)
  have hEnd := ktCoverHomotopy_ends_constant F hF q
    (fun a => (hFp a 1).trans (h₁ a)) 1
  rw [f_eq,g_eq]
  exact hEnd.symm

#print axioms ktCoverLift_on_parameter_neighborhood
#print axioms ktActualHomotopyLift_existsUnique
#print axioms ktCoverHomotopy_ends_constant
#print axioms ktActualPathLift_endpoints_of_fixed_homotopy

end CannasHarness.Ch17ActualKodairaThurston
