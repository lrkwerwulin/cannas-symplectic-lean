import CannasHarness.CodexAIGCChapter24NativeMomentFaceTangent
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

/-! Native linear-form bridge for the actual (possibly nonzero) abelian
moment level. The vertical directions are precisely the radical of
the restricted actual pairing. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open scoped Manifold ContDiff
open CannasHarness.Smooth.Ch23MomentImage

namespace CannasHarness.Smooth.Ch24FiniteSlice

variable {D G E M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CommGroup G] [TopologicalSpace G] [ChartedSpace D G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  {ψ : SmoothAction D G E M} {η : SymplecticForm E M} {μ : M → D →L[ℝ] ℝ}

local notation "Fμ" => (D →L[ℝ] ℝ)
local notation "Iₑ" => 𝓘(ℝ,E)

/-- View the actual ambient two-form evaluation as a bilinear pairing,
without choosing a basis or a musical equivalence. -/
def nativeLevelAmbientBilin (η : SymplecticForm E M) (x : M) : LinearMap.BilinForm ℝ E := by
  let A : E [⋀^Fin 2]→L[ℝ] ℝ := η.form x
  let e := ContinuousAlternatingMap.ofSubsingletonLIE
    (𝕜 := ℝ) (E := E) (F := ℝ) (0 : Fin 1)
  refine
    { toFun := fun v ↦ (e.symm (A.curryLeft v)).toLinearMap
      map_add' := ?_
      map_smul' := ?_ }
  · intro a b
    ext v
    change e.symm (A.curryLeft (a+b)) v = e.symm (A.curryLeft a) v + e.symm (A.curryLeft b) v
    rw [map_add,map_add]
    rfl
  · intro r a
    ext v
    change e.symm (A.curryLeft (r • a)) v = r • e.symm (A.curryLeft a) v
    rw [map_smul,map_smul]
    rfl

theorem nativeLevelAmbientBilin_eval (η : SymplecticForm E M) (x : M) (u v : E) :
    nativeLevelAmbientBilin η x u v = Form.eval₂ η.form x u v := by
  let A : E [⋀^Fin 2]→L[ℝ] ℝ := η.form x
  let e := ContinuousAlternatingMap.ofSubsingletonLIE
    (𝕜 := ℝ) (E := E) (F := ℝ) (0 : Fin 1)
  have h := congrArg (fun B : E [⋀^Fin 1]→L[ℝ] ℝ ↦ B ![v]) (e.apply_symm_apply (A.curryLeft u))
  exact h

theorem nativeLevelAmbientBilin_skew (η : SymplecticForm E M) (x : M) (u v : E) :
    nativeLevelAmbientBilin η x u v = -nativeLevelAmbientBilin η x v u := by
  rw [nativeLevelAmbientBilin_eval,nativeLevelAmbientBilin_eval]
  let A : E [⋀^Fin 2]→L[ℝ] ℝ := η.form x
  have h := A.toAlternatingMap.map_swap ![v,u] (by decide : (0 : Fin 2) ≠ 1)
  have he : (![v,u] : Fin 2 → E) ∘ Equiv.swap 0 1 = ![u,v] := by
    funext i
    fin_cases i <;> rfl
  change A (![v,u] ∘ Equiv.swap 0 1) = -A ![v,u] at h
  rwa [he] at h

theorem nativeLevelAmbientBilin_nondegenerate (η : SymplecticForm E M) (x : M) :
    (nativeLevelAmbientBilin η x).Nondegenerate := by
  constructor
  · intro v hv
    exact η.isSymplectic.2.2 x v (fun w ↦ (nativeLevelAmbientBilin_eval η x v w).symm.trans (hv w))
  · intro v hv
    exact η.isSymplectic.2.2 x v (fun w ↦ by
      rw [← nativeLevelAmbientBilin_eval,nativeLevelAmbientBilin_skew η x v w,hv w,neg_zero])

/-- The actual moment differential component, equal to the actual
pairing with the infinitesimal orbit vector. -/
theorem nativeLevelAmbientBilin_dMoment (hμ : IsMomentMap ψ η μ)
    (x : M) (u : E) (w : D) :
    momentLinear (E := E) μ x u w = nativeLevelAmbientBilin η x (orbitLinear ψ x w) u := by
  let L : Fμ →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ w
  have hL : MDifferentiableAt 𝓘(ℝ,Fμ) 𝓘(ℝ,ℝ) L (μ x) :=
    L.differentiableAt.mdifferentiableAt
  have hd := mfderiv_comp x hL (hμ.smooth.mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv,L.fderiv] at hd
  have he := congrArg (fun A : E →L[ℝ] ℝ ↦ A u) hd
  change mfderiv Iₑ 𝓘(ℝ,ℝ) (fun q : M ↦ μ q w) x u = momentLinear (E := E) μ x u w at he
  rw [nativeLevelAmbientBilin_eval]
  exact he.symm.trans (hμ.hamiltonian w x u)

/-- The actual orbit space and the actual level kernel are mutual
orthogonals for the ambient pairing. The first equality is the
moment identity and the second is finite-dimensional duality. -/
theorem nativeLevel_orthogonal_pair (hμ : IsMomentMap ψ η μ) (x : M) :
    let B := nativeLevelAmbientBilin η x
    let K := momentKernel (E := E) μ x
    let O := (orbitLinear ψ x).range
    B.orthogonal O = K ∧ B.orthogonal K = O := by
  dsimp only
  let B := nativeLevelAmbientBilin η x
  let K := momentKernel (E := E) μ x
  let O := (orbitLinear ψ x).range
  have hK : B.orthogonal O = K := by
    ext u
    rw [LinearMap.BilinForm.mem_orthogonal_iff]
    constructor
    · intro hu
      change momentLinear (E := E) μ x u = 0
      apply ContinuousLinearMap.ext
      intro w
      exact (nativeLevelAmbientBilin_dMoment hμ x u w).trans (hu _ ⟨w,rfl⟩)
    · intro hu v hv
      obtain ⟨w,rfl⟩ := hv
      change B (orbitLinear ψ x w) u = 0
      rw [show B (orbitLinear ψ x w) u = momentLinear (E := E) μ x u w from
        (nativeLevelAmbientBilin_dMoment hμ x u w).symm]
      exact congrArg (fun t : Fμ ↦ t w) (show momentLinear (E := E) μ x u = 0 from hu)
  have hRefl : B.IsRefl := by
    intro u v h
    change B v u = 0
    rw [show B v u = -B u v from nativeLevelAmbientBilin_skew η x v u,h,neg_zero]
  refine ⟨hK,?_⟩
  change B.orthogonal K = O
  rw [← hK]
  exact LinearMap.BilinForm.orthogonal_orthogonal
    (nativeLevelAmbientBilin_nondegenerate η x) hRefl O

/-- Actual horizontality of the restricted form on either slot. -/
theorem nativeLevel_pairing_vertical_zero (hμ : IsMomentMap ψ η μ) (x : M)
    {v w : E} (hv : v ∈ (orbitLinear ψ x).range) (hw : w ∈ momentKernel (E := E) μ x) :
    nativeLevelAmbientBilin η x v w = 0 ∧ nativeLevelAmbientBilin η x w v = 0 := by
  have hp := (nativeLevel_orthogonal_pair hμ x).1
  have h := (LinearMap.BilinForm.mem_orthogonal_iff.mp (hp.symm ▸ hw)) v hv
  exact ⟨h,by rw [nativeLevelAmbientBilin_skew η x w v,h,neg_zero]⟩

/-- In the abelian case the actual infinitesimal orbit is tangent to
this exact level, and is exactly the restricted radical. -/
theorem nativeLevel_restricted_radical (hμ : IsMomentMap ψ η μ) (x : M)
    (v : E) :
    v ∈ (orbitLinear ψ x).range ↔
      v ∈ momentKernel (E := E) μ x ∧
        ∀ w ∈ momentKernel (E := E) μ x, nativeLevelAmbientBilin η x v w = 0 := by
  constructor
  · intro hv
    exact ⟨orbitRange_le_momentKernel ψ η μ hμ x hv,
      fun _ hw ↦ (nativeLevel_pairing_vertical_zero hμ x hv hw).1⟩
  · intro hv
    rw [← (nativeLevel_orthogonal_pair hμ x).2,LinearMap.BilinForm.mem_orthogonal_iff]
    intro w hw
    change nativeLevelAmbientBilin η x w v = 0
    rw [nativeLevelAmbientBilin_skew η x w v,hv.2 w hw,neg_zero]

end CannasHarness.Smooth.Ch24FiniteSlice
