import CannasHarness.Chapter17ActualHopfCubeNativeBoundaryAndRank

/-! An explicit kernel certificate for the ordered Pfaffian on the
genuine four-vector clock frame, without arbitrary coordinates,
an orientation assumption, or a determinant library. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 850000

noncomputable section
open scoped BigOperators

namespace CannasHarness.Ch17ActualHopf
open Smooth.Ch11ActualS3Stereo

def hopfCubeClockComponent (i : Fin 4) : HopfClockPlane →L[ℝ] ℝ :=
  Fin.cases (ContinuousLinearMap.fst ℝ ℝ X3)
    (fun j => (ContinuousLinearMap.proj j).comp (ContinuousLinearMap.snd ℝ ℝ X3)) i

theorem hopfCubeClockComponent_basis (i j : Fin 4) :
    hopfCubeClockComponent i (hopfCubeClockBasis j) = if i=j then 1 else 0 := by
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
  · rfl
  · simp [hopfCubeClockComponent,hopfCubeClockBasis,Ne.symm (Fin.succ_ne_zero j)]
  · simp [hopfCubeClockComponent,hopfCubeClockBasis]
  · by_cases h : i=j
    · subst j
      simp [hopfCubeClockComponent,hopfCubeClockBasis]
    · simp [hopfCubeClockComponent,hopfCubeClockBasis,h]

theorem hopfCubeClockComponent_separates (z w : HopfClockPlane)
    (h : ∀ i, hopfCubeClockComponent i z = hopfCubeClockComponent i w) : z=w :=
  Prod.ext (h 0) (funext fun j => h j.succ)

theorem hopfCubeClockBasis_expansion (z : HopfClockPlane) :
    (∑ i : Fin 4, hopfCubeClockComponent i z • hopfCubeClockBasis i) = z := by
  apply hopfCubeClockComponent_separates
  intro j
  simp [map_sum,map_smul,hopfCubeClockComponent_basis,smul_eq_mul,mul_ite,eq_comm (a:=j)]

theorem hopfClockSkew_nondegenerate_ordered_pfaffian_ne_zero
    (C : HopfClockBilinear) (hs : ∀ u v, C u v = - C v u)
    (hn : ∀ u, (∀ v, C u v=0) → u=0) :
    let b := fun i j => C (hopfCubeClockBasis i) (hopfCubeClockBasis j)
    b 0 1 * b 2 3 - b 0 2 * b 1 3 + b 0 3 * b 1 2 ≠ 0 := by
  let e := hopfCubeClockBasis
  let b := fun i j => C (e i) (e j)
  change b 0 1 * b 2 3 - b 0 2 * b 1 3 + b 0 3 * b 1 2 ≠ 0
  intro hp
  have hsk (i j : Fin 4) : b i j = -b j i := hs (e i) (e j)
  have hd (i : Fin 4) : b i i = 0 := by linarith only [hsk i i]
  have hcover (u : HopfClockPlane) (hu : ∀ i, C u (e i)=0) : u=0 := by
    apply hn u
    intro v
    rw [← hopfCubeClockBasis_expansion v, map_sum]
    simp [e, map_smul, hu]
  let k := b 1 2 • e 0 - b 0 2 • e 1 + b 0 1 • e 2
  have hk (j : Fin 4) : C k (e j) =
      b 1 2 * b 0 j - b 0 2 * b 1 j + b 0 1 * b 2 j := by
    simp [k,b,map_add,map_sub,map_smul,smul_apply,smul_eq_mul]
  have hk0 : k=0 := by
    apply hcover
    intro j
    rw [hk]
    fin_cases j
    · change b 1 2 * b 0 0 - b 0 2 * b 1 0 + b 0 1 * b 2 0 = 0
      rw [hd 0,hsk 1 0,hsk 2 0]
      ring
    · change b 1 2 * b 0 1 - b 0 2 * b 1 1 + b 0 1 * b 2 1 = 0
      rw [hd 1,hsk 2 1]
      ring
    · change b 1 2 * b 0 2 - b 0 2 * b 1 2 + b 0 1 * b 2 2 = 0
      rw [hd 2]
      ring
    · change b 1 2 * b 0 3 - b 0 2 * b 1 3 + b 0 1 * b 2 3 = 0
      linear_combination hp
  have h01 : b 0 1=0 := by
    have hh := congrArg (hopfCubeClockComponent 2) hk0
    norm_num [k,e,map_add,map_sub,map_smul,hopfCubeClockComponent_basis,smul_eq_mul,Fin.ext_iff] at hh
    exact hh
  have h02 : b 0 2=0 := by
    have hh := congrArg (hopfCubeClockComponent 1) hk0
    norm_num [k,e,map_add,map_sub,map_smul,hopfCubeClockComponent_basis,smul_eq_mul,Fin.ext_iff] at hh
    exact hh
  let l := b 1 3 • e 0 - b 0 3 • e 1 + b 0 1 • e 3
  have hl (j : Fin 4) : C l (e j) =
      b 1 3 * b 0 j - b 0 3 * b 1 j + b 0 1 * b 3 j := by
    simp [l,b,map_add,map_sub,map_smul,smul_apply,smul_eq_mul]
  have hl0 : l=0 := by
    apply hcover
    intro j
    rw [hl]
    fin_cases j
    · change b 1 3 * b 0 0 - b 0 3 * b 1 0 + b 0 1 * b 3 0 = 0
      rw [hd 0,hsk 1 0,hsk 3 0]
      ring
    · change b 1 3 * b 0 1 - b 0 3 * b 1 1 + b 0 1 * b 3 1 = 0
      rw [hd 1,hsk 3 1]
      ring
    · change b 1 3 * b 0 2 - b 0 3 * b 1 2 + b 0 1 * b 3 2 = 0
      rw [hsk 3 2]
      linear_combination -hp
    · change b 1 3 * b 0 3 - b 0 3 * b 1 3 + b 0 1 * b 3 3 = 0
      rw [hd 3]
      ring
  have h03 : b 0 3=0 := by
    have hh := congrArg (hopfCubeClockComponent 1) hl0
    norm_num [l,e,map_add,map_sub,map_smul,hopfCubeClockComponent_basis,smul_eq_mul,Fin.ext_iff] at hh
    exact hh
  have hzero : e 0 = 0 := by
    apply hcover
    intro j
    change b 0 j = 0
    fin_cases j
    · exact hd 0
    · exact h01
    · exact h02
    · exact h03
  have h := congrArg (hopfCubeClockComponent 0) hzero
  norm_num [e,hopfCubeClockComponent_basis] at h

#print axioms hopfCubeClockComponent_basis
#print axioms hopfCubeClockComponent_separates
#print axioms hopfCubeClockBasis_expansion
#print axioms hopfClockSkew_nondegenerate_ordered_pfaffian_ne_zero

end CannasHarness.Ch17ActualHopf
