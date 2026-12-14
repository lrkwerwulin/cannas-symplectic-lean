import Mathlib.Analysis.Normed.Module.Alternating.Curry
import Mathlib.Data.Real.Basic

/-! The linear-algebra step of the signed marked moment calculation.
The orthogonal of an actual split kernel is read via its actual
normal-coordinate lifts, not a dimension comparison. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

noncomputable section
namespace Cannas.ActualBookNearbyFree
open Set Function
open scoped BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The literal insertion in the first slot of the continuous
alternating two-tensor, as a continuous linear covector. -/
def bookTwoTensorLeftContraction (Ω : E [⋀^Fin 2]→L[ℝ] ℝ) (v : E) : E →L[ℝ] ℝ :=
  (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜:=ℝ) (E:=E) (F:=ℝ) (0:Fin 1)).symm
    ((Ω.curryLeft (n:=1)) v)

theorem book_two_tensor_left_contraction_apply (Ω : E [⋀^Fin 2]→L[ℝ] ℝ) (v w : E) :
    bookTwoTensorLeftContraction Ω v w = Ω ![v,w] := by
  let L := ContinuousAlternatingMap.ofSubsingletonLIE (𝕜:=ℝ) (E:=E) (F:=ℝ) (0:Fin 1)
  have h := L.apply_symm_apply ((Ω.curryLeft (n:=1)) v)
  exact congrArg (fun A : E [⋀^Fin 1]→L[ℝ] ℝ => A ![w]) h

private theorem book_two_tensor_pair_sub_left (Ω : E [⋀^Fin 2]→L[ℝ] ℝ) (u v w : E) :
    Ω ![u-v,w] = Ω ![u,w] - Ω ![v,w] :=
  congrArg (fun A : E [⋀^Fin 1]→L[ℝ] ℝ => A ![w]) ((Ω.curryLeft (n:=1)).map_sub u v)

variable {ι : Type*} [Fintype ι]
local notation "Y" => (ι → ℝ)

/-- Coordinates of the genuine covector on a finite marked real
clock; each coefficient is its value at the positive unit axis. -/
theorem book_marked_clock_covector_axis_sum (f : Y →L[ℝ] ℝ) (u : Y) :
    letI := Classical.decEq ι
    f u = ∑ i, f (Pi.single i 1) * u i := by
  classical
  calc
    f u = f (∑ i, Pi.single i (u i)) := congrArg f (LinearMap.sum_single_apply (fun _ : ι => ℝ) u).symm
    _ = ∑ i, f (Pi.single i (u i)) := map_sum f _ _
    _ = ∑ i, f (Pi.single i 1) * u i := by
      apply Finset.sum_congr rfl
      intro i _
      have h : Pi.single i (u i) = u i • Pi.single i (1:ℝ) := by
        ext j
        by_cases h' : j = i <;> simp [h']
      rw [h,map_smul,smul_eq_mul,mul_comm]

/-- The orthogonal characterization uses the actual marked
Hamiltonian equation and the given right inverse of the derivative.
The original ambient two-tensor need only be pointwise nondegenerate. -/
theorem book_marked_hamiltonian_kernel_orthogonal
    (Ω : E [⋀^Fin 2]→L[ℝ] ℝ)
    (D : E →L[ℝ] Y) (R : Y →L[ℝ] E) (X : Y →L[ℝ] E)
    (hR : D.comp R = ContinuousLinearMap.id ℝ Y)
    (hΩ : ∀ v : E, (∀ w : E, Ω ![v,w] = 0) → v = 0)
    (hH : ∀ u v, Ω ![X u,v] = ∑ i, u i * (D v) i) (v : E) :
    (∀ w : E, D w = 0 → Ω ![v,w] = 0) ↔ ∃ a : Y, X a = v := by
  classical
  constructor
  · intro hv
    let K := bookTwoTensorLeftContraction Ω v
    let L : Y →L[ℝ] ℝ := K.comp R
    let a : Y := fun i => L (Pi.single i 1)
    have hSplit (u : Y) : D (R u) = u := DFunLike.congr_fun hR u
    have hC (w : E) : Ω ![v,w] = ∑ i, a i * (D w) i := by
      have hK : D (w - R (D w)) = 0 := by rw [map_sub,hSplit,sub_self]
      have hZ : K (w - R (D w)) = 0 :=
        (book_two_tensor_left_contraction_apply Ω v _).trans (hv _ hK)
      rw [map_sub,sub_eq_zero] at hZ
      exact (book_two_tensor_left_contraction_apply Ω v w).symm.trans
        (hZ.trans (book_marked_clock_covector_axis_sum L (D w)))
    have hZero : v-X a = 0 := hΩ _ (fun w => by
      rw [book_two_tensor_pair_sub_left,hC,hH,sub_self])
    exact ⟨a,(sub_eq_zero.mp hZero).symm⟩
  · rintro ⟨a,rfl⟩ w hw
    simp [hH,hw]

/-- Regularity forces the actual marked infinitesimal orbit map to
be injective; this tests against each genuinely reachable normal
clock direction rather than assuming infinitesimal freeness. -/
theorem book_marked_hamiltonian_orbit_injective
    (Ω : E [⋀^Fin 2]→L[ℝ] ℝ)
    (D : E →L[ℝ] Y) (R : Y →L[ℝ] E) (X : Y →L[ℝ] E)
    (hR : D.comp R = ContinuousLinearMap.id ℝ Y)
    (hH : ∀ u v, Ω ![X u,v] = ∑ i, u i * (D v) i) :
    Injective X := by
  classical
  intro a b h
  funext i
  have hSplit (u : Y) : D (R u) = u := DFunLike.congr_fun hR u
  have hAxis (k : Y) : Ω ![X k,R (Pi.single i 1)] = k i := by
    rw [hH,hSplit]
    simp [Pi.single_apply,mul_ite]
  exact (hAxis a).symm.trans ((congrArg (fun w : E => Ω ![w,R (Pi.single i 1)]) h).trans (hAxis b))

end Cannas.ActualBookNearbyFree
