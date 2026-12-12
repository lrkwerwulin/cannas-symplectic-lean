import CannasHarness.Chapter30ActualSkewDarbouxPlane
import CannasHarness.Chapter30ActualCanonicalPfaffianEvaluation
import Mathlib.LinearAlgebra.Basis.Fin
import Mathlib.LinearAlgebra.Basis.Prod

/-! Build the actual paired Darboux basis by splitting off a normalized
plane and recursing on its genuine orthogonal remainder. No historical
missing symplectic linear normal-form object is used. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
noncomputable section
open Set Function Module
namespace CannasHarness.Smooth.Ch30ActualTopWedge

def actualPairSuccIndex (n : ℕ) : (Bool ⊕ (Fin n×Bool)) ≃ (Fin (n+1)×Bool) where
  toFun := Sum.elim (fun b => (0,b)) (fun p => (p.1.succ,p.2))
  invFun := fun p => Fin.cases (Sum.inl p.2) (fun i => Sum.inr (i,p.2)) p.1
  left_inv := by
    rintro (b | ⟨i,b⟩) <;> simp
  right_inv := by
    rintro ⟨i,b⟩
    refine Fin.cases ?_ (fun j=> ?_) i <;> simp

@[simp] theorem actual_pair_succ_index_symm_zero (n : ℕ) (a : Bool) :
    (actualPairSuccIndex n).symm (0,a)=Sum.inl a := by simp [actualPairSuccIndex]

@[simp] theorem actual_pair_succ_index_symm_succ (n : ℕ) (i : Fin n) (a : Bool) :
    (actualPairSuccIndex n).symm (i.succ,a)=Sum.inr (i,a) := by simp [actualPairSuccIndex]

private def actualBooleanPlaneBasis : Basis Bool ℝ (ℝ×ℝ) :=
  (Basis.finTwoProd ℝ).reindex finTwoEquiv

private theorem actual_boolean_plane_basis_false : actualBooleanPlaneBasis false=((1:ℝ),0) := by
  rw [actualBooleanPlaneBasis,Basis.reindex_apply,show finTwoEquiv.symm false=(0:Fin 2) from by decide]
  exact Basis.finTwoProd_zero ℝ

private theorem actual_boolean_plane_basis_true : actualBooleanPlaneBasis true=((0:ℝ),1) := by
  rw [actualBooleanPlaneBasis,Basis.reindex_apply,show finTwoEquiv.symm true=(1:Fin 2) from by decide]
  exact Basis.finTwoProd_one ℝ

universe u

theorem actual_nondegenerate_paired_darboux_basis (n : ℕ) :
    ∀ {V : Type u} [AddCommGroup V] [Module ℝ V] [Module.Finite ℝ V]
      (B : LinearMap.BilinForm ℝ V) (_hAlt : B.IsAlt)
      (_hND : ∀ u : V, (∀ v : V, B u v=0) → u=0)
      (_hD : Module.finrank ℝ V=2*n),
      ∃ b : Basis (Fin n×Bool) ℝ V,
        ∀ p q : Fin n×Bool, B (b p) (b q)=canonicalPairedSkew (Fin n) p q := by
  induction n with
  | zero =>
    intro V _ _ _ B _ _ hD
    let i : Fin (Module.finrank ℝ V) ≃ (Fin 0×Bool) :=
      Fintype.equivOfCardEq (by simp [hD])
    exact ⟨(Module.finBasis ℝ V).reindex i,fun p _ => Fin.elim0 p.1⟩
  | succ n IH =>
    intro V _ _ _ B hAlt hND hD
    have hPos : 0<Module.finrank ℝ V := by omega
    obtain ⟨e,f,hEF⟩ := actual_unit_skew_pair_exists B hND hPos
    let K := ActualPairedKernel B e f
    have hDimK : Module.finrank ℝ K=2*n := by
      have H := actual_paired_kernel_rank_relation B hAlt e f hEF
      change 2+Module.finrank ℝ K=Module.finrank ℝ V at H
      omega
    have hAltK : (B.restrict K).IsAlt := fun u => hAlt (u:V)
    obtain ⟨c,hc⟩ := IH (B.restrict K) hAltK
      (fun x hxy => actual_paired_kernel_nondegenerate B hAlt hND e f hEF x hxy) hDimK
    let L := actualPairedPlaneSplit B hAlt e f hEF
    let d := ((actualBooleanPlaneBasis.prod c).map L).reindex (actualPairSuccIndex n)
    have hD0 (a : Bool) : d (0,a)=if a then f else e := by
      simp only [d,Basis.reindex_apply,actual_pair_succ_index_symm_zero,Basis.map_apply,Basis.prod_apply,
        Sum.elim_inl,Function.comp_apply,LinearMap.inl_apply,L]
      cases a
      · rw [actual_boolean_plane_basis_false]
        change actualPairedPlaneSplit B hAlt e f hEF (((1:ℝ),0),0)=e
        rw [actual_paired_plane_split_apply]
        simp
      · rw [actual_boolean_plane_basis_true]
        change actualPairedPlaneSplit B hAlt e f hEF (((0:ℝ),1),0)=f
        rw [actual_paired_plane_split_apply]
        simp
    have hDS (i : Fin n) (a : Bool) : d (i.succ,a)=((c (i,a)):V) := by
      simp only [d,Basis.reindex_apply,actual_pair_succ_index_symm_succ,Basis.map_apply,
        Basis.prod_apply,Sum.elim_inr,Function.comp_apply,LinearMap.inr_apply,L]
      change actualPairedPlaneSplit B hAlt e f hEF ((0:ℝ×ℝ),c (i,a))=_
      rw [actual_paired_plane_split_apply]
      simp
    have hE (x : K) : B e (x:V)=0 :=
      ((actual_paired_kernel_mem B e f x).mp x.property).2
    have hF (x : K) : B (x:V) f=0 :=
      ((actual_paired_kernel_mem B e f x).mp x.property).1
    have hE' (x : K) : B (x:V) e=0 := (hAlt.neg_eq e x).symm.trans (neg_eq_zero.mpr (hE x))
    have hF' (x : K) : B f (x:V)=0 := (hAlt.neg_eq x f).symm.trans (neg_eq_zero.mpr (hF x))
    have hFE : B f e=(-1:ℝ) := (hAlt.neg_eq e f).symm.trans (congrArg Neg.neg hEF)
    refine ⟨d,?_⟩
    rintro ⟨i,a⟩ ⟨j,b⟩
    refine Fin.cases ?_ (fun i' => ?_) i
    · refine Fin.cases ?_ (fun j' => ?_) j
      · cases a <;> cases b <;> simp [hD0,hAlt.self_eq_zero,hEF,hFE,canonicalPairedSkew,pairSlotWeight]
      · cases a <;> simp [hD0,hDS,hE,hF',canonicalPairedSkew,Ne.symm (Fin.succ_ne_zero j')]
    · refine Fin.cases ?_ (fun j' => ?_) j
      · cases b <;> simp [hD0,hDS,hE',hF,canonicalPairedSkew]
      · rw [hDS,hDS]
        have h := hc (i',a) (j',b)
        change B (c (i',a)) (c (j',b)) = canonicalPairedSkew (Fin n) (i',a) (j',b) at h
        rw [h]
        simp [canonicalPairedSkew]

#print axioms actual_nondegenerate_paired_darboux_basis
end CannasHarness.Smooth.Ch30ActualTopWedge
