import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.Ring

/-! True ordered transport of a finite list of directional flows.
No commutativity and no differentiability in the choice of direction
are used. This is generic support; original actual flows and a
native band homeomorphism are assembled in later modules. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 16000000
noncomputable section
open Set Topology Function Manifold
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30BookCircle

variable {ι M : Type*}

def actualOrderedMomentTransport (g : ι→M×ℝ→M) (t : ι→ℝ) (s : List ι) (p : M) : M :=
  s.foldl (fun q i => g i (q,t i)) p

@[simp] theorem actualOrderedMomentTransport_nil (g : ι→M×ℝ→M) (t : ι→ℝ) (p : M) :
    actualOrderedMomentTransport g t [] p=p := rfl

@[simp] theorem actualOrderedMomentTransport_cons (g : ι→M×ℝ→M) (t : ι→ℝ)
    (s : List ι) (i : ι) (p : M) :
    actualOrderedMomentTransport g t (i::s) p=actualOrderedMomentTransport g t s (g i (p,t i)) := rfl

theorem actualOrderedMomentTransport_append (g : ι→M×ℝ→M) (t : ι→ℝ)
    (l s : List ι) (p : M) :
    actualOrderedMomentTransport g t (l++s) p=
      actualOrderedMomentTransport g t s (actualOrderedMomentTransport g t l p) := by
  simp only [actualOrderedMomentTransport,List.foldl_append]

/-- Actual reverse order with negated times is a left inverse. No
two distinct directional maps are assumed to commute. -/
theorem actualOrderedMomentTransport_reverse_inverse (g : ι→M×ℝ→M)
    (hInv : ∀ i p t, g i (g i (p,t),-t)=p) (t : ι→ℝ) (s : List ι) (p : M) :
    actualOrderedMomentTransport g (fun i => -t i) s.reverse (actualOrderedMomentTransport g t s p)=p := by
  induction s generalizing p with
  | nil => rfl
  | cons i s ih =>
      rw [actualOrderedMomentTransport_cons,List.reverse_cons,actualOrderedMomentTransport_append,ih]
      exact hInv i p (t i)

/-- Every constituent identity at zero gives the actual original
identity at zero, even before imposing any regularity restrictions. -/
theorem actualOrderedMomentTransport_zero (g : ι→M×ℝ→M)
    (hg : ∀ i p, g i (p,0)=p) (s : List ι) (p : M) :
    actualOrderedMomentTransport g (fun _ => 0) s p=p := by
  induction s generalizing p with
  | nil => rfl
  | cons i s ih => rw [actualOrderedMomentTransport_cons,hg,ih]

theorem actualOrderedMomentTransport_intertwine {G : Type*} (act : G→M→M)
    (g : ι→M×ℝ→M) (h : ∀ i (a : G) p t, g i (act a p,t)=act a (g i (p,t)))
    (t : ι→ℝ) (s : List ι) (a : G) (p : M) :
    actualOrderedMomentTransport g t s (act a p)=act a (actualOrderedMomentTransport g t s p) := by
  induction s generalizing p with
  | nil => rfl
  | cons i s ih =>
      rw [actualOrderedMomentTransport_cons,actualOrderedMomentTransport_cons,h,ih]

section Smooth
variable {E A H U : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [TopologicalSpace H]
  [TopologicalSpace A] [ChartedSpace H A]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)

/-- Native ordered transport is genuinely smooth when the parameter
and the individual evaluation maps actually are. -/
theorem actualOrderedMomentTransport_contMDiff (IA : ModelWithCorners ℝ U H)
    (g : ι→M×ℝ→M) (hg : ∀ i, ContMDiff (ModelWithCorners.prod IE IR) IE ∞ (g i))
    (t : ι→A→ℝ) (ht : ∀ i, ContMDiff IA IR ∞ (t i))
    (s : List ι) (p : A→M) (hp : ContMDiff IA IE ∞ p) :
    ContMDiff IA IE ∞ (fun a => actualOrderedMomentTransport g (fun i => t i a) s (p a)) := by
  induction s generalizing p with
  | nil => exact hp
  | cons i s ih =>
      exact ih (fun a => g i (p a,t i a)) ((hg i).comp (hp.prodMk (ht i)))
end Smooth

section Metric
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The actual moment translates by the sum of the actual directional
shifts. The bound budgets one true time width per step; it remains
valid for every intermediate point, not only the initial point. -/
theorem actualOrderedMomentTransport_moment_translation
    (g : ι→M×ℝ→M) (μ : M→F) (e : ι→F) (he : ∀ i, ‖e i‖≤1)
    (a : F) (R T : ℝ) (hT : 0<T)
    (hg : ∀ i p, dist (μ p) a+T*‖e i‖≤R →
      ∀ t∈Ioo (-T) T, μ (g i (p,t))=μ p+t • e i)
    (t : ι→ℝ) (ht : ∀ i, |t i|<T) (s : List ι) (p : M)
    (hB : dist (μ p) a+((s.length:ℝ)+1)*T≤R) :
    μ (actualOrderedMomentTransport g t s p)=μ p+(s.map (fun i => t i • e i)).sum := by
  induction s generalizing p with
  | nil => simp
  | cons i s ih =>
      let q := g i (p,t i)
      have hlen : 1≤(((i::s).length:ℕ):ℝ)+1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
      have hm : T*‖e i‖≤(((i::s).length:ℕ):ℝ)*T+T := by
        calc
          T*‖e i‖=‖e i‖*T := mul_comm _ _
          _≤((((i::s).length:ℕ):ℝ)+1)*T :=
            mul_le_mul_of_nonneg_right ((he i).trans hlen) hT.le
          _=_ := by rw [add_mul,one_mul]
      have hCore : dist (μ p) a+T*‖e i‖≤R := by
        rw [add_mul,one_mul] at hB
        exact (add_le_add le_rfl hm).trans hB
      have hStep : μ q=μ p+t i • e i := hg i p hCore _ (abs_lt.mp (ht i))
      have hDist : dist (μ q) (μ p)≤T := by
        rw [hStep,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs]
        exact (mul_le_of_le_one_right (abs_nonneg _) (he i)).trans (ht i).le
      have hq : dist (μ q) a+((s.length:ℝ)+1)*T≤R := by
        calc
          _≤(T+dist (μ p) a)+((s.length:ℝ)+1)*T := by
            exact add_le_add ((dist_triangle _ _ _).trans (add_le_add hDist le_rfl)) le_rfl
          _=dist (μ p) a+(((((i::s).length:ℕ):ℝ))+1)*T := by
            simp only [List.length_cons,Nat.cast_add,Nat.cast_one]
            ring
          _≤R := hB
      rw [actualOrderedMomentTransport_cons,ih q hq,hStep,List.map_cons,List.sum_cons,add_assoc]
end Metric

#print axioms actualOrderedMomentTransport_reverse_inverse
#print axioms actualOrderedMomentTransport_zero
#print axioms actualOrderedMomentTransport_intertwine
#print axioms actualOrderedMomentTransport_contMDiff
#print axioms actualOrderedMomentTransport_moment_translation
end CannasHarness.Smooth.Ch30BookCircle
