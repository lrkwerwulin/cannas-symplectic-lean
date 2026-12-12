import CannasHarness.Chapter28MinimalHalfspaceSelection
import Mathlib.Topology.Order.Compact
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! The unchanged selected normals have full actual REAL rank:
compact nonempty carrier rules out every common tangent direction.
The literal coefficient-to-normal sum is surjective, not assumed. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2200000
noncomputable section
open Set Topology Module
namespace CannasHarness.Chapter28CompactHalfspaceNormalRank
open CannasHarness.Chapter28MinimalHalfspaceSelection
variable {V I : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  (L : I→V→L[ℝ]ℝ) (c : I→ℝ) (P : Set V)
  (S : ActualIrredundantHalfspaceSelection L c P)

def actualSelectedNormalReadout : V→L[ℝ](S.indices→ℝ) :=
  ContinuousLinearMap.pi (fun i : S.indices ↦ L i.val)

/-- The common kernel is derived from compactness, by constructing an
actual entire affine line in P if a nonzero direction were present. -/
theorem actual_selected_normal_common_kernel (hP : IsCompact P) (hne : P.Nonempty)
    (v : V) (hv : ∀i∈S.indices,L i v=0) : v=0 := by
  classical
  by_contra hv0
  obtain ⟨p,hp⟩ := hne
  have hAll (t : ℝ) : p+t•v∈P := by
    rw [S.carrier]
    intro i hi
    have hpi : L i p≤c i := by rw [S.carrier] at hp;exact hp i hi
    simpa only [map_add,map_smul,hv i hi,smul_zero,add_zero] using hpi
  let f : V→ℝ := fun x ↦ ‖x-p‖
  have hf : Continuous f := by fun_prop
  obtain ⟨r,hr⟩ := (hP.image hf).exists_isGreatest ⟨f p,⟨p,hp,rfl⟩⟩
  have hr0 : 0≤r := by have h := hr.2 ⟨p,hp,rfl⟩;simpa [f] using h
  have hn : 0<‖v‖ := norm_pos_iff.mpr hv0
  let t := (r+1)/‖v‖
  have ht : 0<t := div_pos (by linarith) hn
  have hb := hr.2 (show f (p+t•v)∈f '' P from ⟨p+t•v,hAll t,rfl⟩)
  change ‖(p+t•v)-p‖≤r at hb
  rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos ht] at hb
  change (r+1)/‖v‖*‖v‖≤r at hb
  rw [div_mul_cancel₀ _ hn.ne'] at hb
  linarith

theorem actual_selected_normal_readout_injective (hP : IsCompact P) (hne : P.Nonempty) :
    Function.Injective (actualSelectedNormalReadout L c P S) := by
  intro x y hxy
  apply sub_eq_zero.mp
  apply actual_selected_normal_common_kernel L c P S hP hne (x-y)
  intro i hi
  rw [map_sub]
  exact sub_eq_zero.mpr (congrFun hxy ⟨i,hi⟩)

/-- The literal sum of the original covectors with real coefficients. -/
def actualSelectedRealNormalSum : (S.indices→ℝ)→ₗ[ℝ]Module.Dual ℝ V where
  toFun a := ∑i,a i•(L i.val).toLinearMap
  map_add' a b := by simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' r a := by
    simp only [Pi.smul_apply,smul_eq_mul,mul_smul,Finset.smul_sum,RingHom.id_apply]

theorem actual_selected_dual_readout_is_normal_sum (f : Module.Dual ℝ (S.indices→ℝ)) :
    (actualSelectedNormalReadout L c P S).toLinearMap.dualMap f=
      actualSelectedRealNormalSum L c P S (fun i ↦ f ((Pi.basisFun ℝ S.indices) i)) := by
  classical
  ext x
  have h := congrArg f ((Pi.basisFun ℝ S.indices).sum_repr (actualSelectedNormalReadout L c P S x))
  change f (actualSelectedNormalReadout L c P S x)=(∑i,f ((Pi.basisFun ℝ S.indices) i)•(L i.val).toLinearMap) x
  have h2 : f (actualSelectedNormalReadout L c P S x)=
      ∑i,(actualSelectedNormalReadout L c P S x) i*f ((Pi.basisFun ℝ S.indices) i) := by
    simpa only [map_sum,map_smul,smul_eq_mul,Pi.basisFun_repr] using h.symm
  rw [h2,LinearMap.sum_apply]
  simp only [LinearMap.smul_apply,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  change L i.val x*f ((Pi.basisFun ℝ S.indices) i)=f ((Pi.basisFun ℝ S.indices) i)*L i.val x
  exact mul_comm _ _

/-- This real surjectivity is proved; no integral surjectivity or
connectedness of a future torus kernel is inferred from it. -/
theorem actual_selected_real_normal_sum_surjective (hP : IsCompact P) (hne : P.Nonempty) :
    Function.Surjective (actualSelectedRealNormalSum L c P S) := by
  intro g
  obtain ⟨f,hf⟩ := LinearMap.dualMap_surjective_of_injective
    (f := (actualSelectedNormalReadout L c P S).toLinearMap)
    (actual_selected_normal_readout_injective L c P S hP hne) g
  exact ⟨fun i ↦ f ((Pi.basisFun ℝ S.indices) i),
    (actual_selected_dual_readout_is_normal_sum L c P S f).symm.trans hf⟩

theorem actual_selected_normal_rank_bound [FiniteDimensional ℝ V]
    (hP : IsCompact P) (hne : P.Nonempty) : Module.finrank ℝ V≤S.indices.card := by
  have h := LinearMap.finrank_le_finrank_of_injective
    (f := (actualSelectedNormalReadout L c P S).toLinearMap)
    (actual_selected_normal_readout_injective L c P S hP hne)
  simpa only [Module.finrank_fintype_fun_eq_card,Fintype.card_coe] using h

end CannasHarness.Chapter28CompactHalfspaceNormalRank
