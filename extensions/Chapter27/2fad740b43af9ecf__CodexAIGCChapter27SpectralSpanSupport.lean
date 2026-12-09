import CannasHarness.CodexAIGCChapter27EigenbasisDiagonal
import CannasHarness.CodexAIGCChapter27GramHessianParity
import Mathlib.LinearAlgebra.Dimension.Constructions

noncomputable section

namespace CannasHarness.Chapter27SpectralSpanSupport

open Set
open Chapter27GramHessianParity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- In its actual spectral eigenbasis, an eigenvalue-selected span is
exactly the functions supported at the corresponding diagonal indices. -/
theorem spectral_span_map_basis (T : E →ₗ[ℝ] E) (hT : T.IsSymmetric) (p : ℝ → Prop) :
    let b := hT.eigenvectorBasis rfl
    let e := b.toBasis.equivFun
    (gramSpectralSpan T p).map e.toLinearMap =
      Pi.spanSubset ℝ {i | p (hT.eigenvalues rfl i)} := by
  classical
  let b := hT.eigenvectorBasis rfl
  let e := b.toBasis.equivFun
  let w := hT.eigenvalues rfl
  let V := gramSpectralSpan T p
  let U := Pi.spanSubset ℝ {i | p (w i)}
  change V.map e.toLinearMap = U
  have hcoords (x : E) (i : Fin (Module.finrank ℝ E)) :
      e (T x) i = w i * e x i := by
    simpa only [e, Module.Basis.equivFun_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      RCLike.ofReal_real_eq_id, id_eq] using hT.eigenvectorBasis_apply_self_apply rfl x i
  apply le_antisymm
  · apply (Submodule.map_le_iff_le_comap).mpr
    apply Submodule.span_le.mpr
    rintro x ⟨r,hr,hx⟩
    change e x ∈ U
    apply Pi.mem_spanSubset_iff.mpr
    intro i hi
    have hne : w i ≠ r := fun h ↦ hi (show p (w i) from h.symm ▸ hr)
    have heq : w i * e x i = r * e x i := by
      rw [← hcoords, hx, map_smul]
      rfl
    exact (mul_eq_zero.mp (show (w i - r) * e x i = 0 by rw [sub_mul,heq,sub_self])).resolve_left
      (sub_ne_zero.mpr hne)
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    refine ⟨b i,Submodule.subset_span ?_,?_⟩
    · exact ⟨w i,hi,by
        simpa only [w,b,RCLike.ofReal_real_eq_id,id_eq] using hT.apply_eigenvectorBasis rfl i⟩
    · change b.toBasis.equivFun (b.toBasis i) = Pi.basisFun ℝ _ i
      simp

theorem spectral_span_finrank (T : E →ₗ[ℝ] E) (hT : T.IsSymmetric) (p : ℝ → Prop) :
    Module.finrank ℝ (gramSpectralSpan T p) =
      ({i | p (hT.eigenvalues rfl i)} : Set (Fin (Module.finrank ℝ E))).ncard := by
  rw [← Pi.dim_spanSubset (R := ℝ)]
  rw [← spectral_span_map_basis T hT]
  exact (LinearEquiv.finrank_map_eq _ _).symm

end CannasHarness.Chapter27SpectralSpanSupport
