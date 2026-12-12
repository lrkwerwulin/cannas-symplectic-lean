import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Complex.Basic

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 12000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Function Set Filter Topology
namespace CannasHarness.Chapter28ActualTwoPathLocalMaximum

variable {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem actualDirectionalHeight_hasDerivAt (f:E→ℝ) (a u:E) (t:ℝ)
    (h:DifferentiableAt ℝ f (a+t • u)) :
    HasDerivAt (fun s:ℝ↦f (a+s • u)) (fderiv ℝ f (a+t • u) u) t := by
  have hg : HasDerivAt (fun s:ℝ↦a+s • u) u t := by
    simpa only [id_eq,one_smul] using (((hasDerivAt_id t).smul_const u).const_add a)
  exact h.hasFDerivAt.comp_hasDerivAt t hg

/-- Two paths remain in one original open chart: first through the
fixed directions, then through the true moving two-plane. The
height stays constant on the first and strictly decreases on the
second when its complex coordinate is nonzero. The result is LOCAL. -/
theorem actualTwoPath_localMaximum (f:E→ℝ) (c:E→L[ℝ]ℂ) (P:ℂ→L[ℝ]E)
    (hPC:∀z:ℂ,c (P z)=z)
    (U:Set E) (hU:IsOpen U) (h0:(0:E)∈U)
    (hDiff:∀y∈U,DifferentiableAt ℝ f y)
    (hFixed:∀y∈U,c y=0→fderiv ℝ f y=0)
    (hPlane:∀y∈U,∀(z:ℂ)(s:ℝ),0<s→z≠0→c y=s • z→fderiv ℝ f y (P z)<0) :
    ∃V:Set E,IsOpen V ∧ (0:E)∈V ∧ V⊆U ∧
      ∀x∈V,f x≤f 0 ∧ (f x=f 0 ↔ c x=0) := by
  obtain ⟨r,hr,hrU⟩ := Metric.isOpen_iff.mp hU 0 h0
  let L := P.comp c
  let C : E→L[ℝ]E := ContinuousLinearMap.id ℝ E-L
  let V : Set E := {x|‖C x‖+‖L x‖<r}
  have hV : IsOpen V := isOpen_lt (C.continuous.norm.add L.continuous.norm) continuous_const
  have hV0 : (0:E)∈V := by
    change ‖C 0‖+‖L 0‖<r
    simpa only [map_zero,norm_zero,add_zero] using hr
  have hAdd (x:E) : C x+L x=x := by
    change (x-L x)+L x=x
    exact sub_add_cancel _ _
  have hSub (x:E) (hx:x∈V) : x∈U := by
    apply hrU
    rw [Metric.mem_ball,dist_zero_right,←hAdd x]
    exact (norm_add_le _ _).trans_lt hx
  refine ⟨V,hV,hV0,hSub,?_⟩
  intro x hx
  let a := C x
  let u := L x
  let z := c x
  let S := Icc (0:ℝ) 1
  let g := fun t:ℝ↦f (0+t • a)
  let k := fun t:ℝ↦f (a+t • u)
  have hC0 : c a=0 := by
    change c (x-P (c x))=0
    rw [map_sub,hPC,sub_self]
  have hu : u=P z := rfl
  have haddu : a+u=x := hAdd x
  have hB : ‖a‖+‖u‖<r := hx
  have hScale (t:ℝ) (ht:t∈S) (v:E) : ‖t • v‖≤‖v‖ := by
    rw [norm_smul,Real.norm_of_nonneg ht.1]
    nlinarith [mul_le_mul_of_nonneg_right ht.2 (norm_nonneg v)]
  have hgU (t:ℝ) (ht:t∈S) : (0:E)+t • a∈U := by
    apply hrU
    rw [Metric.mem_ball,dist_zero_right,zero_add]
    have hh := hScale t ht a
    linarith only [hh,hB,norm_nonneg u]
  have hkU (t:ℝ) (ht:t∈S) : a+t • u∈U := by
    apply hrU
    rw [Metric.mem_ball,dist_zero_right]
    exact (norm_add_le _ _).trans_lt ( (add_le_add le_rfl (hScale t ht u)).trans_lt hB )
  have hgD (t:ℝ) (ht:t∈S) : HasDerivAt g 0 t := by
    have htU := hgU t ht
    have hh := actualDirectionalHeight_hasDerivAt f 0 a t (hDiff _ htU)
    have hFt : c ((0:E)+t • a)=0 := by rw [zero_add,map_smul,hC0,smul_zero]
    rw [hFixed _ htU hFt,zero_apply] at hh
    exact hh
  have hgCont : ContinuousOn g S := fun t ht↦(hgD t ht).continuousAt.continuousWithinAt
  have hgDiff : DifferentiableOn ℝ g (interior S) :=
    fun t ht↦(hgD t (interior_subset ht)).differentiableAt.differentiableWithinAt
  have hgZero (t:ℝ) (ht:t∈interior S) : deriv g t=0 := (hgD t (interior_subset ht)).deriv
  have h0s : (0:ℝ)∈S := ⟨le_rfl,zero_le_one⟩
  have h1s : (1:ℝ)∈S := ⟨zero_le_one,le_rfl⟩
  have hgLe := monotoneOn_of_deriv_nonneg (convex_Icc (0:ℝ) 1) hgCont hgDiff
    (fun t ht↦(hgZero t ht).symm ▸ le_rfl) h0s h1s zero_le_one
  have hgGe := antitoneOn_of_deriv_nonpos (convex_Icc (0:ℝ) 1) hgCont hgDiff
    (fun t ht↦(hgZero t ht).symm ▸ le_rfl) h0s h1s zero_le_one
  have hFlat : f a=f 0 := by
    have he : g 1=g 0 := le_antisymm hgGe hgLe
    simpa only [g,one_smul,zero_smul,zero_add] using he
  by_cases hz:z=0
  · have hu0 : u=0 := by rw [hu,hz,map_zero]
    have hax : a=x := by simpa only [hu0,add_zero] using haddu
    have hxx : f x=f 0 := hax ▸ hFlat
    exact ⟨hxx.le, ⟨fun _↦hz,fun _↦hxx⟩⟩
  · have hkD (t:ℝ) (ht:t∈S) : HasDerivAt k (fderiv ℝ f (a+t • u) u) t :=
      actualDirectionalHeight_hasDerivAt f a u t (hDiff _ (hkU t ht))
    have hkCont : ContinuousOn k S := fun t ht↦(hkD t ht).continuousAt.continuousWithinAt
    have hkNeg (t:ℝ) (ht:t∈interior S) : deriv k t<0 := by
      have hs := interior_subset ht
      rw [(hkD t hs).deriv]
      have hT : 0<t := by
        have hh := ht
        change t∈interior (Icc (0:ℝ) 1) at hh
        rw [interior_Icc] at hh
        exact hh.1
      have he : c (a+t • u)=t • z := by rw [map_add,map_smul,hC0,hu,hPC,zero_add]
      have hy := hPlane (a+t • u) (hkU t hs) z t hT hz he
      rwa [←hu] at hy
    have hLess : k 1<k 0 := (strictAntiOn_of_deriv_neg (convex_Icc (0:ℝ) 1) hkCont hkNeg) h0s h1s zero_lt_one
    have hLess' : f x<f a := by simpa only [k,one_smul,zero_smul,add_zero,haddu] using hLess
    rw [hFlat] at hLess'
    exact ⟨hLess'.le,⟨fun h↦False.elim (hLess'.ne h),fun h↦False.elim (hz h)⟩⟩

#print axioms actualTwoPath_localMaximum
end CannasHarness.Chapter28ActualTwoPathLocalMaximum
