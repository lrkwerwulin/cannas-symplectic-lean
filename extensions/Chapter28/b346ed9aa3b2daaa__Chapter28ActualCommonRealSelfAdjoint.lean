import CannasHarness.Chapter28ActualPositiveMetricRayleigh
import CannasHarness.Chapter28ActualOrbitSymplecticSubspace
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Data.Nat.Find

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module
open LinearMap (BilinForm)
namespace CannasHarness.Chapter28ActualCommonRealSelfAdjoint
open CannasHarness.Chapter28ActualPositiveMetricRayleigh
open CannasHarness.Chapter28ActualSymplecticMetricSkew
open CannasHarness.Chapter28ActualOrbitSymplecticSubspace

variable {ι E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation V "ᵒ[" g "]" => Submodule.orthogonalBilin g V

/-- Actual joint eigenvectors of an arbitrarily indexed real operator
family. There is no finite-family or simple-eigenvalue assumption. -/
def ActualCommonRealEigenvector (F:ι→E→ₗ[ℝ]E) (v:E) : Prop :=
  ∀i:ι,∃r:ℝ,F i v=r • v

def ActualInvariantFamily (F:ι→E→ₗ[ℝ]E) (V:Submodule ℝ E) : Prop :=
  ∀(i:ι)(x:E), x∈V→F i x∈V

def actualFamilyRestriction (F:ι→E→ₗ[ℝ]E) (V:Submodule ℝ E) (hV:ActualInvariantFamily F V)
    (i:ι) : V→ₗ[ℝ]V :=
  ((F i).comp V.subtype).codRestrict V (fun x:V↦hV i x.val x.property)

variable [FiniteDimensional ℝ E]

/-- There is a real common nonzero eigenvector for the entire commuting
metric-symmetric family. A nontrivial invariant subspace of minimal
dimension is found first; an actual Rayleigh eigenvalue on it has an
invariant eigenspace, so that eigenspace is the whole chosen subspace. -/
theorem exists_actualCommonRealEigenvector (g:BilinForm ℝ E) (F:ι→E→ₗ[ℝ]E)
    (hG:∀x y:E,g x y=g y x) (hP:∀x:E,x≠0→0<g x x)
    (hS:∀(i:ι)(x y:E),g (F i x) y=g x (F i y))
    (hC:∀(i j:ι)(x:E),F i (F j x)=F j (F i x))
    {x₀:E} (hx₀:x₀≠0) :
    ∃v:E,v≠0 ∧ ActualCommonRealEigenvector F v := by
  classical
  let P (n:ℕ) : Prop :=
    ∃V:Submodule ℝ E, V≠⊥ ∧ ActualInvariantFamily F V ∧ finrank ℝ V=n
  have hTop : (⊤:Submodule ℝ E)≠⊥ := by
    intro h
    have hx : x₀∈(⊥:Submodule ℝ E) := h ▸ Submodule.mem_top
    exact hx₀ (by simpa using hx)
  have hEx : ∃n,P n := ⟨_,⊤,hTop,fun _ _ _↦Submodule.mem_top,rfl⟩
  obtain ⟨V,hV,hInv,hD⟩ := Nat.find_spec hEx
  obtain ⟨v,hv,hz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV
  let v₀ : V := ⟨v,hv⟩
  have hz₀ : v₀≠0 := fun h↦hz (congrArg Subtype.val h)
  have hVP (x:V) (hx:x≠0) : 0<(g.restrict V) x x :=
    hP x.val (fun h↦hx (Subtype.ext h))
  refine ⟨v,hz,?_⟩
  intro i
  let T := actualFamilyRestriction F V hInv i
  obtain ⟨w,r,hw,hW⟩ := exists_actualPositiveMetric_eigenvector (g.restrict V) T
    (fun a b↦hG a.val b.val) hVP (fun a b↦hS i a.val b.val) hz₀
  let K : Submodule ℝ E := V ⊓ (F i-r • LinearMap.id).ker
  have hKV : K≤V := inf_le_left
  have iffK (x:E) : x∈K ↔ x∈V ∧ F i x=r • x := by
    change (x∈V ∧ (show E→ₗ[ℝ]E from F i-r • LinearMap.id) x=0) ↔ x∈V ∧ F i x=r • x
    simp only [LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.id_apply,sub_eq_zero]
  have hwK : w.val∈K := (iffK w.val).mpr ⟨w.property,congrArg (fun x:V↦x.val) hW⟩
  have hK : K≠⊥ := by
    intro he
    have hb : w.val∈(⊥:Submodule ℝ E) := he ▸ hwK
    exact hw (Subtype.ext (by simpa using hb))
  have hKI : ActualInvariantFamily F K := by
    intro j x hx
    obtain ⟨hxV,hxF⟩ := (iffK x).mp hx
    refine (iffK (F j x)).mpr ⟨hInv j x hxV,?_⟩
    rw [hC i j x,hxF,map_smul]
  have hMin : Nat.find hEx≤finrank ℝ K :=
    Nat.find_min' hEx (show P (finrank ℝ K) from ⟨K,hK,hKI,rfl⟩)
  have hEq : K=V := Submodule.eq_of_le_of_finrank_le hKV (hD.trans_le hMin)
  exact ⟨r,((iffK v).mp (hEq.symm ▸ hv)).2⟩

/-- The actual common eigenvectors span the entire original real
space, including repetitions. Their span has an invariant
metric-orthogonal complement; the verified real common-eigenvector
argument in a hypothetical nonzero complement gives a contradiction. -/
theorem actualCommonRealEigenvectors_span (g:BilinForm ℝ E) (F:ι→E→ₗ[ℝ]E)
    (hG:∀x y:E,g x y=g y x) (hP:∀x:E,x≠0→0<g x x)
    (hS:∀(i:ι)(x y:E),g (F i x) y=g x (F i y))
    (hC:∀(i j:ι)(x:E),F i (F j x)=F j (F i x)) :
    Submodule.span ℝ {x:E|ActualCommonRealEigenvector F x}=⊤ := by
  let S := Submodule.span ℝ {x:E|ActualCommonRealEigenvector F x}
  let V := Sᵒ[g]
  have hRefl : g.IsRefl := fun x y h↦(hG y x).trans h
  have hSP (x:S) (hx:x≠0) : 0<(g.restrict S) x x :=
    hP x.val (fun h↦hx (Subtype.ext h))
  have hND := actualPositiveMetric_nondegenerate (g.restrict S) hSP
  have hSV : IsCompl S V := actualSymplecticSummand_isCompl_ortho g hRefl S hND
  have hSF : ActualInvariantFamily F S := by
    intro i x hx
    refine Submodule.span_induction (p:=fun y _↦F i y∈S) ?_ ?_ ?_ ?_ hx
    · intro y hy
      obtain ⟨r,hr⟩ := hy i
      rw [hr]
      exact S.smul_mem r (Submodule.subset_span hy)
    · rw [map_zero]
      exact S.zero_mem
    · intro u v _ _ hu hv
      rw [map_add]
      exact S.add_mem hu hv
    · intro a v _ hv
      rw [map_smul]
      exact S.smul_mem a hv
  have hVF : ActualInvariantFamily F V := by
    intro i v hv x hx
    change g x (F i v)=0
    rw [←hS]
    exact hv (F i x) (hSF i x hx)
  let R := actualFamilyRestriction F V hVF
  have hVP (x:V) (hx:x≠0) : 0<(g.restrict V) x x :=
    hP x.val (fun h↦hx (Subtype.ext h))
  change S=⊤
  by_contra hNot
  have hV : V≠⊥ := by
    intro he
    have h := hSV.sup_eq_top
    rw [he,sup_bot_eq] at h
    exact hNot h
  obtain ⟨v,hv,hz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV
  have hne : (⟨v,hv⟩:V)≠0 := fun h↦hz (congrArg Subtype.val h)
  obtain ⟨w,hw,hE⟩ := exists_actualCommonRealEigenvector (g.restrict V) R
    (fun x y↦hG x.val y.val) hVP (fun i x y↦hS i x.val y.val)
    (fun i j x↦Subtype.ext (hC i j x.val)) hne
  have hE' : ActualCommonRealEigenvector F w.val := by
    intro i
    obtain ⟨r,hr⟩ := hE i
    exact ⟨r,congrArg (fun x:V↦x.val) hr⟩
  have hs : w.val∈S := Submodule.subset_span hE'
  exact hw (Subtype.ext (Submodule.disjoint_def.mp hSV.disjoint w.val hs w.property))

#print axioms exists_actualCommonRealEigenvector
#print axioms actualCommonRealEigenvectors_span
end CannasHarness.Chapter28ActualCommonRealSelfAdjoint
