import CannasHarness.Chapter11ViterboActualInducedLiouvilleExterior
import CannasHarness.Chapter11ViterboActualTransverseCollarJet

/-! Native linear-algebra proof that the induced form on the true
transverse hypersurface is a contact form. The original one-form
and original exterior derivative are used, with no contact
nondegeneracy assumed separately. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3900000
set_option synthInstance.maxHeartbeats 470000
noncomputable section
open Set Function Filter Topology Manifold
open scoped ContDiff Manifold RealInnerProductSpace

namespace CannasHarness.Smooth.Ch11ViterboActualTransverseContactKernel
open Ch10GrayNativeContactCoordinates Ch11ViterboActualInducedLiouvilleExterior
open Ch11ViterboActualTransverseCollarJet
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)

private theorem actual_viterbo_standard_inner_pairing_nondegenerate
    (J : E→L[ℝ]E) (hJ : ∀v,J (J v)=-v) (w : E)
    (hw : ∀ v,inner ℝ (J w) v=0) : w=0 := by
  have hh := hw (J w)
  rw [real_inner_self_eq_norm_sq] at hh
  have hz : J w=0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hh)
  have h := hJ w
  rwa [hz,map_zero,eq_neg_iff_add_eq_zero,zero_add] at h

theorem actual_viterbo_transverse_pairing_gives_contact_kernel
    (J : E→L[ℝ]E) (hJ : ∀v,J (J v)=-v) (hJi : ∀v,‖J v‖=‖v‖)
    (D : F→L[ℝ]E) (hD : Injective D) (Y : E) (hTr : Y∉range D)
    (hSpan : ∀z : E,∃ (s : ℝ) (v : F),z=s•Y+D v) :
    let L := (innerSL ℝ (J Y)).comp D
    L≠0 ∧ ∀u : F,L u=0→
      (∀w : F,L w=0→inner ℝ (J (D u)) (D w)=0) → u=0 := by
  let B : E→L[ℝ]Dual E := (innerSL ℝ).comp J
  let L := (B Y).comp D
  have hSkew (a b : E) : B a b=-B b a := by
    change inner ℝ (J a) b=-inner ℝ (J b) a
    rw [actual_viterbo_orthogonal_complex_structure_inner_skew J hJ hJi a b,
      real_inner_comm a (J b)]
  have hSelf (a : E) : B a a=0 := by linarith only [hSkew a a]
  have hNon : ∃ w : F,L w≠0 := by
    by_contra! h
    have hz (v : E) : B Y v=0 := by
      obtain ⟨s,w,rfl⟩ := hSpan v
      rw [map_add,map_smul,hSelf,smul_zero]
      exact (zero_add _).trans (h w)
    have hY : Y=0 := actual_viterbo_standard_inner_pairing_nondegenerate J hJ Y hz
    exact hTr ⟨0,D.map_zero.trans hY.symm⟩
  obtain ⟨v,hV⟩ := hNon
  refine ⟨fun h=>hV (congrArg (fun Q : F→L[ℝ]ℝ=>Q v) h),?_⟩
  intro u hu hk
  let w := (L v)⁻¹ • v
  have hw : L w=1 := by
    change L ((L v)⁻¹ • v)=1
    rw [map_smul,smul_eq_mul,inv_mul_cancel₀ hV]
  let c := B (D u) (D w)
  have hU (v' : F) : B (D u) (D v')=L v' *c := by
    let q := v'-L v'•w
    have hq : L q=0 := by
      change L (v'-L v'•w)=0
      rw [map_sub,map_smul,smul_eq_mul,hw,mul_one,sub_self]
    have h := hk q hq
    change B (D u) (D (v'-L v'•w))=0 at h
    rw [map_sub,map_smul,map_sub,map_smul] at h
    exact sub_eq_zero.mp h
  let z := D u-c•Y
  have hZ (w' : F) : B z (D w')=0 := by
    change B (D u-c•Y) (D w')=0
    rw [map_sub,map_smul]
    change B (D u) (D w')-c*L w'=0
    rw [hU]
    ring
  have hZY : B z Y=0 := by
    change B (D u-c•Y) Y=0
    rw [map_sub,map_smul]
    change B (D u) Y-c*B Y Y=0
    rw [hSelf,mul_zero,sub_zero,hSkew (D u) Y,show B Y (D u)=0 from hu,neg_zero]
  have hAll (v' : E) : B z v'=0 := by
    obtain ⟨s,w',rfl⟩ := hSpan v'
    rw [map_add,map_smul,hZY,hZ,smul_zero,add_zero]
  have hz : z=0 := actual_viterbo_standard_inner_pairing_nondegenerate J hJ z hAll
  have hEq : D u=c•Y := sub_eq_zero.mp hz
  have hZero : c=0 := by
    by_contra h
    apply hTr
    refine ⟨c⁻¹ • u,?_⟩
    rw [map_smul,hEq,smul_smul,inv_mul_cancel₀ h,one_smul]
  apply hD
  rw [hEq,hZero,zero_smul,map_zero]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace F M]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

theorem actual_viterbo_transverse_original_induced_oneform_is_contact
    (J : E→L[ℝ]E) (hJ : ∀v,J (J v)=-v) (hJi : ∀v,‖J v‖=‖v‖)
    (i : M→E) (V : E→E)
    (hImm : ∀p,Injective (mfderiv IF IE i p))
    (hTr : ∀p,V (i p)∉range (mfderiv IF IE i p))
    (hd : Module.finrank ℝ E=1+Module.finrank ℝ F)
    (hSm : (Form.pullback (E:=F) i (actualViterboNativeLiouvillePotential J V)).IsSmooth)
    (hExt : ∀ (p : M) (u v : F),let D : F→L[ℝ]E := mfderiv IF IE i p
      Form.eval₂ (Form.exteriorDerivative (Form.pullback (E:=F) i (actualViterboNativeLiouvillePotential J V)))
        p u v=inner ℝ (J (D u)) (D v)) :
    Form.IsContactForm (Form.pullback (E:=F) i (actualViterboNativeLiouvillePotential J V)) := by
  let α := Form.pullback (E:=F) i (actualViterboNativeLiouvillePotential J V)
  refine ⟨hSm,?_⟩
  intro p
  let D : F→L[ℝ]E := mfderiv IF IE i p
  let Y := V (i p)
  let L := (innerSL ℝ (J Y)).comp D
  obtain ⟨T,hT⟩ := actual_viterbo_transverse_linear_extension_is_equivalence D Y (hImm p) (hTr p) hd
  have hSpan (z : E) : ∃ (s : ℝ) (w : F),z=s•Y+D w := by
    obtain ⟨⟨s,w⟩,h⟩ := T.surjective z
    exact ⟨s,w,h.symm.trans (hT s w)⟩
  obtain ⟨hL,hKer⟩ := actual_viterbo_transverse_pairing_gives_contact_kernel J hJ hJi
    D (hImm p) Y (hTr p) hSpan
  have hEval (v : F) : Form.eval₁ α p v=L v := by
    let A := actualViterboNativeLiouvillePotential J V
    change A (i p) (fun k : Fin 1=>D (![v] k))=L v
    have h : (fun k : Fin 1=>D (![v] k))=![D v] := by
      funext k
      fin_cases k
      rfl
    rw [h]
    exact actual_viterbo_native_liouville_potential_eval J V (i p) (D v)
  constructor
  · intro h
    apply hL
    apply ContinuousLinearMap.ext
    intro v
    have hC : (show Alt1 F from α p)=0 := h
    exact (hEval v).symm.trans (congrArg (fun A : Alt1 F=>A ![v]) hC)
  · intro u hu hk
    exact hKer u ((hEval u).symm.trans hu) (fun w hw=>(hExt p u w).symm.trans (hk w ((hEval w).trans hw)))

#print axioms actual_viterbo_transverse_pairing_gives_contact_kernel
#print axioms actual_viterbo_transverse_original_induced_oneform_is_contact
end CannasHarness.Smooth.Ch11ViterboActualTransverseContactKernel
