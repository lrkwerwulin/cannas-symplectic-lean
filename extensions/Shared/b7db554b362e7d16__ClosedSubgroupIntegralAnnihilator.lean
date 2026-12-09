import CannasHarness.CoordinateKernelComplement
import CannasHarness.ClosedAddGroupQuotient
import CannasHarness.DiscreteLatticeRational

set_option autoImplicit false
noncomputable section
open Set Function Topology
open scoped BigOperators

namespace CannasHarness.ClosedSubgroupIntegralAnnihilator
open ClosedAddGroupQuotient
open DiscreteLatticeRational
open Smooth.Ch27TorusNativeOneParameter Smooth.Ch27IntegralMomentPullback
open Smooth.Ch27CoordinateKernelComplement

/-- The maximal real subspace in a proper closed lift of a torus subgroup
is contained in an integral hyperplane. A coordinate complement in the
quotient makes the image a closed discrete subgroup containing the standard
lattice, so each projected generator can be cleared of denominators. -/
theorem exists_integral_annihilator (n : ℕ)
    (G : AddSubgroup (TorusVector n)) (hG : IsClosed (G : Set (TorusVector n)))
    (hproper : G ≠ ⊤)
    (hInt : ∀ z : Fin n → ℤ, (fun i ↦ (z i : ℝ)) ∈ G) :
    ∃ z : Fin n → ℤ, z ≠ 0 ∧ ∀ x ∈ linePart G, (∑ i, (z i : ℝ) * x i) = 0 := by
  classical
  let V := linePart G
  have hV : V ≠ ⊤ := by
    intro ht
    apply hproper
    exact top_unique fun x _ ↦ linePart_le G (show x ∈ V from ht.symm ▸ Submodule.mem_top)
  letI : IsClosed (V : Set (TorusVector n)) := V.closed_of_finiteDimensional
  obtain ⟨k,idx,_,hA⟩ := exists_coordinate_quotient_equiv n V
  let A := matrixCLM (coordinateColumns idx)
  let Q := LinearEquiv.ofBijective (V.mkQ.comp A.toLinearMap) hA
  let B : TorusVector n →L[ℝ] TorusVector k := (Q.symm.toLinearMap.comp V.mkQ).toContinuousLinearMap
  have hQB (x : TorusVector n) : Q (B x) = V.mkQ x := Q.apply_symm_apply _
  have hBker (x : TorusVector n) : B x = 0 ↔ x ∈ V := by
    rw [← V.ker_mkQ]
    change B x = 0 ↔ V.mkQ x = 0
    rw [← hQB, ← Q.map_zero]
    exact Q.injective.eq_iff.symm
  have hBsur : Surjective B := Q.symm.surjective.comp V.mkQ_surjective
  let H := G.map B.toLinearMap.toAddMonoidHom
  let Hq := G.map V.mkQ.toAddMonoidHom
  have hsat (x : TorusVector n) : B x ∈ H ↔ x ∈ G := by
    constructor
    · rintro ⟨y,hy,he⟩
      have hxy : B (x-y) = 0 := by
        rw [map_sub, show B y = B x from he, sub_self]
      have h := G.add_mem (linePart_le G ((hBker _).1 hxy)) hy
      rwa [sub_add_cancel] at h
    · intro hx
      exact ⟨x,hx,rfl⟩
  have hH : IsClosed (H : Set (TorusVector k)) := by
    have ho := B.toLinearMap.isOpenMap_of_finiteDimensional hBsur
    have hq : IsQuotientMap B := ho.isQuotientMap B.continuous hBsur
    apply (hq.isCoinducing.isClosed_preimage).1
    have he : B ⁻¹' (H : Set (TorusVector k)) = (G : Set (TorusVector n)) := Set.ext hsat
    exact he ▸ hG
  letI : DiscreteTopology Hq := discrete_quotient_linePart G hG
  let toQ (y : H) : Hq :=
    ⟨Q y.val, by
      obtain ⟨x,hx,he⟩ := y.property
      have ht : B x = y.val := he
      rw [← ht, hQB]
      exact ⟨x,hx,rfl⟩⟩
  have htC : Continuous toQ :=
    (Q.toContinuousLinearEquiv.continuous.comp continuous_subtype_val).subtype_mk _
  have htI : Injective toQ := by
    intro x y h
    have he : Q x.val = Q y.val := congrArg (fun w : Hq ↦ (w : TorusVector n ⧸ V)) h
    exact Subtype.ext (Q.injective he)
  letI : DiscreteTopology H := DiscreteTopology.of_continuous_injective htC htI
  have hBA (x : TorusVector k) : B (A x) = x := Q.symm_apply_apply _
  have hStd (r : Fin k) : (Pi.single r 1 : TorusVector k) ∈ H := by
    let e : TorusVector k := Pi.single r 1
    have hh : A e ∈ G := by
      change matrixCLM (coordinateColumns idx) (Pi.single r 1) ∈ G
      rw [coordinateColumns_single]
      have h : (Pi.single (idx r) (1 : ℝ) : TorusVector n) =
          fun i ↦ ((Pi.single (idx r) (1 : ℤ) : Fin n → ℤ) i : ℝ) := by
        funext i
        by_cases hi : i = idx r <;> simp [hi]
      rw [h]
      exact hInt _
    change e ∈ H
    rw [← hBA e]
    exact (hsat _).2 hh
  have hIntH (z : Fin k → ℤ) : (fun i ↦ (z i : ℝ)) ∈ H := by
    have hh : (∑ i, (z i : ℤ) • (Pi.single i (1 : ℝ) : TorusVector k)) ∈ H :=
      H.sum_mem (fun i _ ↦ H.zsmul_mem (hStd i) _)
    have he : (∑ i, (z i : ℤ) • (Pi.single i (1 : ℝ) : TorusVector k)) =
        (fun i ↦ (z i : ℝ)) := by
      rw [← Finset.univ_sum_single (fun i ↦ (z i : ℝ))]
      apply Finset.sum_congr rfl
      intro i _
      funext j
      by_cases hij : j = i <;> simp [hij, ← Int.cast_smul_eq_zsmul ℝ, smul_eq_mul]
    rw [he] at hh
    exact hh
  let u (i : Fin n) : TorusVector n := Pi.single i 1
  have hu (i : Fin n) : u i ∈ G := by
    have he : u i = fun j ↦ ((Pi.single i (1 : ℤ) : Fin n → ℤ) j : ℝ) := by
      funext j
      by_cases hj : j = i <;> simp [u,hj]
    rw [he]
    exact hInt _
  have hden (i : Fin n) : ∃ N : ℤ, N ≠ 0 ∧ ∃ c : Fin k → ℤ, (N : ℝ) • B (u i) = fun r ↦ (c r : ℝ) :=
    exists_integer_multiple_of_mem H hH hIntH (B (u i)) ((hsat _).2 (hu i))
  choose N hN c hc using hden
  have hk : ∃ j : Fin k, True := by
    by_contra! hh
    apply hV
    exact top_unique fun x _ ↦ (hBker _).1 (funext fun i ↦ (hh i).elim)
  obtain ⟨j,_⟩ := hk
  let a (i : Fin n) := (∏ t ∈ Finset.univ.erase i, N t) * c i j
  let F : ℤ := ∏ i, N i
  have hF : F ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ hN i
  have ha (i : Fin n) : (a i : ℝ) = (F : ℝ) * B (u i) j := by
    have hh := congrFun (hc i) j
    change (N i : ℝ) * B (u i) j = (c i j : ℝ) at hh
    simp only [a, Int.cast_mul]
    rw [← hh, ← mul_assoc, ← Int.cast_mul, Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  have hA' (x : TorusVector n) : (∑ i, (a i : ℝ) * x i) = (F : ℝ) * B x j := by
    have hx : x = ∑ i, x i • u i := by
      rw [← Finset.univ_sum_single x]
      apply Finset.sum_congr rfl
      intro i _
      funext j
      by_cases hij : j = i <;> simp [hij,u]
    conv_rhs => rw [hx,map_sum]
    rw [Finset.sum_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [ha, map_smul]
    change (F : ℝ) * B (u i) j * x i = (F : ℝ) * (x i * B (u i) j)
    ring
  have hane : a ≠ 0 := by
    intro he
    let ej : TorusVector k := Pi.single j 1
    have hh := hA' (A ej)
    rw [hBA, he] at hh
    simp [ej] at hh
    exact hF (Int.cast_eq_zero.mp hh.symm)
  refine ⟨a,hane, fun x hx ↦ ?_⟩
  rw [hA', (hBker _).2 hx]
  exact mul_zero _

end CannasHarness.ClosedSubgroupIntegralAnnihilator
