import CannasHarness.Chapter11HoferNativeBishopFarAffineFixedDiskC0
import CannasHarness.Chapter11HoferNativeCountableDiagonals

/-! A countable compact exhaustion glues limits of genuine nested
subsequences of one family. No compatibility of candidate limits
or simultaneous subsequence is assumed. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 11500000
set_option synthInstance.maxHeartbeats 650000
noncomputable section
open Set Filter Metric Function
open scoped Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch11HoferNativeBoundary
local notation "P" => CylinderModel

theorem native_hofer_affine_C0_exhaustion_same_diagonal
    {Y : Type*} [MetricSpace Y]
    (f : ℕ→P→Y)
    (hFixed : ∀ (s : ℕ→ℕ),StrictMono s→∀ m : ℕ,
      ∃ (t : ℕ→ℕ) (v : P→Y),StrictMono t ∧
        TendstoUniformlyOn (fun n=>f (s (t n))) v atTop (closedBall (0:P) ((m:ℝ)+1))) :
    ∃ (τ : ℕ→ℕ) (g : P→Y),StrictMono τ ∧
      (∀ L : ℝ,TendstoUniformlyOn (fun n=>f (τ n)) g atTop (closedBall (0:P) L)) ∧
      TendstoLocallyUniformly (fun n=>f (τ n)) g atTop := by
  classical
  let B := fun m : ℕ=>closedBall (0:P) ((m:ℝ)+1)
  let T := {s : ℕ→ℕ // StrictMono s}
  let next (m : ℕ) (s : T) : ℕ→ℕ := (hFixed s.1 s.2 m).choose
  let value (m : ℕ) (s : T) : P→Y := (hFixed s.1 s.2 m).choose_spec.choose
  have hNext (m : ℕ) (s : T) : StrictMono (next m s) :=
    (hFixed s.1 s.2 m).choose_spec.choose_spec.1
  have hValue (m : ℕ) (s : T) :
      TendstoUniformlyOn (fun n=>f (s.1 (next m s n))) (value m s) atTop (B m) :=
    (hFixed s.1 s.2 m).choose_spec.choose_spec.2
  let chain : ℕ→T := Nat.rec ⟨id,strictMono_id⟩ (fun m u=>
    ⟨u.1∘next m u,u.2.comp (hNext m u)⟩)
  let s := fun m=>(chain m).1
  let t := fun m=>next m (chain m)
  let G := fun m=>value m (chain m)
  let τ := fun m=>s m m
  have hD := native_hofer_nested_actual_subsequences_strict_diagonal s t
    (fun m=>(chain m).2) (fun m=>hNext m (chain m)) (fun _=>rfl)
  have hEach (m : ℕ) : TendstoUniformlyOn (fun n=>f (τ n)) (G m) atTop (B m) := by
    obtain ⟨u,hu,hEq⟩ := hD.2 (m+1)
    have hLimit : TendstoUniformlyOn (fun n=>f (s (m+1) n)) (G m) atTop (B m) :=
      hValue m (chain m)
    exact native_hofer_uniform_on_actual_window_of_eventual_cofinal_reindex f (G m) (B m)
      (s (m+1)) τ u hu hEq hLimit
  have hCover (q : P) : ∃ m : ℕ,q∈B m := by
    obtain ⟨m,hm⟩ := exists_nat_gt ‖q‖
    exact ⟨m,mem_closedBall_zero_iff.mpr (by linarith)⟩
  let g := fun q=>G (Nat.find (hCover q)) q
  have hAgree (m : ℕ) (q : P) (hq : q∈B m) : g q=G m q :=
    tendsto_nhds_unique ((hEach (Nat.find (hCover q))).tendsto_at (Nat.find_spec (hCover q)))
      ((hEach m).tendsto_at hq)
  have hUniform (L : ℝ) :
      TendstoUniformlyOn (fun n=>f (τ n)) g atTop (closedBall (0:P) L) := by
    obtain ⟨m,hm⟩ := exists_nat_gt L
    have hSub : closedBall (0:P) L⊆B m :=
      closedBall_subset_closedBall (by linarith)
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hEach m) ε hε] with n hn
    intro q hq
    rw [hAgree m q (hSub hq)]
    exact hn q (hSub hq)
  refine ⟨τ,g,hD.1,hUniform,tendstoLocallyUniformly_iff_forall_isCompact.mpr ?_⟩
  intro K hK
  obtain ⟨L,hL⟩ := hK.isBounded.subset_closedBall (0:P)
  exact (hUniform L).mono hL

#print axioms native_hofer_affine_C0_exhaustion_same_diagonal
end CannasHarness.Smooth.Ch11HoferNativeBubble
