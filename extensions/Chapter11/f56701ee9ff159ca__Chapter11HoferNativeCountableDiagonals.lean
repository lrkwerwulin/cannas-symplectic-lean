import CannasHarness.Chapter11HoferNativeSingularDiskReebTransversePatch

/-! Genuine nested subsequence indices and one strict diagonal in the
original sequence. At each earlier stage the diagonal is eventually
an actual cofinal reindexing, not a separate chosen limit sequence. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 14500000
set_option synthInstance.maxHeartbeats 950000
noncomputable section
open Set Filter Function Metric
open scoped Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary

theorem native_hofer_nested_actual_subsequences_strict_diagonal
    (s t : ℕ→ℕ→ℕ) (hs : ∀ j,StrictMono (s j)) (ht : ∀ j,StrictMono (t j))
    (hStep : ∀ j,s (j+1)=s j∘t j) :
    let σ := fun j=>s j j
    StrictMono σ ∧ ∀ n,∃ u : ℕ→ℕ,Tendsto u atTop atTop ∧
      (fun j=>s n (u j))=ᶠ[atTop] σ := by
  classical
  let σ := fun j=>s j j
  have hσ : StrictMono σ := strictMono_nat_of_lt_succ (fun j=>by
    change s j j<s (j+1) (j+1)
    rw [hStep j]
    exact hs j (lt_of_lt_of_le (Nat.lt_succ_self j) (show j+1≤t j (j+1) from (ht j).id_le (j+1))))
  have hR (n m : ℕ) (h : n≤m) : range (s m)⊆range (s n) := by
    induction h with
    | refl => exact Subset.rfl
    | @step m h ih =>
      rw [hStep m]
      exact fun _ ⟨j,hj⟩=>ih ⟨t m j,hj⟩
  refine ⟨hσ,?_⟩
  intro n
  let u : ℕ→ℕ := fun j=>if h : n≤j then Classical.choose (hR n j h ⟨j,rfl⟩) else 0
  have hId (j : ℕ) (hj : n≤j) : s n (u j)=σ j := by
    have h := Classical.choose_spec (hR n j hj (show σ j∈range (s j) from ⟨j,rfl⟩))
    simpa only [u,dif_pos hj] using h
  have hId' : (fun j=>s n (u j))=ᶠ[atTop] σ := (eventually_ge_atTop n).mono hId
  refine ⟨u,tendsto_atTop.mpr (fun b=>?_ ),hId'⟩
  have hb := hσ.tendsto_atTop.eventually (eventually_ge_atTop (s n b))
  filter_upwards [hb,hId'] with j hj hEq
  exact (hs n).le_iff_le.mp (hj.trans_eq hEq.symm)

theorem native_hofer_uniform_on_actual_window_of_eventual_cofinal_reindex
    {X Y : Type*} [PseudoMetricSpace Y] (F : ℕ→X→Y) (g : X→Y) (K : Set X)
    (s σ u : ℕ→ℕ) (hu : Tendsto u atTop atTop)
    (hEq : (fun j=>s (u j))=ᶠ[atTop] σ)
    (h : TendstoUniformlyOn (fun j=>F (s j)) g atTop K) :
    TendstoUniformlyOn (fun j=>F (σ j)) g atTop K := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have hN := hu.eventually (Metric.tendstoUniformlyOn_iff.mp h ε hε)
  filter_upwards [hN,hEq] with j hj hE
  intro z hz
  simpa only [hE] using hj z hz

#print axioms native_hofer_nested_actual_subsequences_strict_diagonal
#print axioms native_hofer_uniform_on_actual_window_of_eventual_cofinal_reindex
end CannasHarness.Smooth.Ch11HoferNativeBoundary
