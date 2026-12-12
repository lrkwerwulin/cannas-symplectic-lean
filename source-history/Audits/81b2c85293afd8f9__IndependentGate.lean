import CannasHarness.Chapter05SecondIterateComplete
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasSecondIterationRaw
open CannasHarness.Smooth
open Ch05NativeCriticalSelector Ch05IterateDifferential Ch05SecondIterateComplete
section General
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local instance generatingProductCharts : ChartedSpace (E×E) (M×M) := by
  change ChartedSpace (ModelProd E E) (M×M)
  infer_instance

theorem raw_literal (f : M×M→ℝ) (φ : CotangentBundle E M→CotangentBundle E M) :
    secondIterateGeneratingStatement (E:=E) f φ := second_iterate_generating_proposition_5_2 f φ

theorem raw_expanded (f : M×M→ℝ) (φ : CotangentBundle E M→CotangentBundle E M)
    (hg : GeneratesCotangentMap (E:=E) f φ) (z : M×M→M)
    (hz : ∀ x y : M,IsNondegenerateCriticalPoint (E:=E) (fun w : M => f (x,w)+f (w,y)) (z (x,y)) ∧
      ∀ w : M,mfderiv IE IR (fun r : M => f (x,r)+f (r,y)) w=0→w=z (x,y)) :
    ContMDiff 𝓘(ℝ,E×E) IR ∞ (fun xy : M×M => f (xy.1,z xy)+f (z xy,xy.2)) ∧
      ∀ p q : CotangentBundle E M,(φ∘φ) p=q ↔
        p.snd=partialX (E:=E) (fun xy : M×M => f (xy.1,z xy)+f (z xy,xy.2)) p.proj q.proj ∧
        q.snd= -partialY (E:=E) (fun xy : M×M => f (xy.1,z xy)+f (z xy,xy.2)) p.proj q.proj :=
  actual_second_iterate_generates f φ hg z hz

theorem raw_selector_smooth (f : M×M→ℝ) (hf : ContMDiff 𝓘(ℝ,E×E) IR ∞ f) (z : M×M→M)
    (hz : ∀ x y : M,IsNondegenerateCriticalPoint (E:=E) (fun w : M => f (x,w)+f (w,y)) (z (x,y)) ∧
      ∀ w : M,mfderiv IE IR (fun r : M => f (x,r)+f (r,y)) w=0→w=z (x,y)) :
    ContMDiff 𝓘(ℝ,E×E) IE ∞ z := middle_selector_smooth f hf z hz

theorem raw_action_smooth (f : M×M→ℝ) (hf : ContMDiff 𝓘(ℝ,E×E) IR ∞ f) (z : M×M→M)
    (hz : ∀ x y : M,IsNondegenerateCriticalPoint (E:=E) (fun w : M => f (x,w)+f (w,y)) (z (x,y)) ∧
      ∀ w : M,mfderiv IE IR (fun r : M => f (x,r)+f (r,y)) w=0→w=z (x,y)) :
    ContMDiff 𝓘(ℝ,E×E) IR ∞ (fun xy : M×M => f (xy.1,z xy)+f (z xy,xy.2)) :=
  iterate_smooth f hf z (middle_selector_smooth f hf z hz)

theorem raw_partialX (f : M×M→ℝ) (hf : ContMDiff 𝓘(ℝ,E×E) IR ∞ f) (z : M×M→M)
    (hz : ∀ x y : M,IsNondegenerateCriticalPoint (E:=E) (fun w : M => f (x,w)+f (w,y)) (z (x,y)) ∧
      ∀ w : M,mfderiv IE IR (fun r : M => f (x,r)+f (r,y)) w=0→w=z (x,y)) (x y : M) :
    partialX (E:=E) (fun xy : M×M => f (xy.1,z xy)+f (z xy,xy.2)) x y=partialX (E:=E) f x (z (x,y)) :=
  iterate_partialX f hf z (middle_selector_smooth f hf z hz) (fun a b => (hz a b).1.1) x y

theorem raw_partialY (f : M×M→ℝ) (hf : ContMDiff 𝓘(ℝ,E×E) IR ∞ f) (z : M×M→M)
    (hz : ∀ x y : M,IsNondegenerateCriticalPoint (E:=E) (fun w : M => f (x,w)+f (w,y)) (z (x,y)) ∧
      ∀ w : M,mfderiv IE IR (fun r : M => f (x,r)+f (r,y)) w=0→w=z (x,y)) (x y : M) :
    partialY (E:=E) (fun xy : M×M => f (xy.1,z xy)+f (z xy,xy.2)) x y=partialY (E:=E) f (z (x,y)) y :=
  iterate_partialY f hf z (middle_selector_smooth f hf z hz) (fun a b => (hz a b).1.1) x y

theorem raw_actual_graph (f : M×M→ℝ) (φ : CotangentBundle E M→CotangentBundle E M)
    (hg : GeneratesCotangentMap (E:=E) f φ) (z : M×M→M)
    (hz : ∀ x y : M,IsNondegenerateCriticalPoint (E:=E) (fun w : M => f (x,w)+f (w,y)) (z (x,y)) ∧
      ∀ w : M,mfderiv IE IR (fun r : M => f (x,r)+f (r,y)) w=0→w=z (x,y))
    (p q : CotangentBundle E M) : φ (φ p)=q ↔
      p.snd=partialX (E:=E) (fun xy : M×M => f (xy.1,z xy)+f (z xy,xy.2)) p.proj q.proj ∧
      q.snd= -partialY (E:=E) (fun xy : M×M => f (xy.1,z xy)+f (z xy,xy.2)) p.proj q.proj :=
  (actual_second_iterate_generates f φ hg z hz).2 p q

theorem raw_book_equation (f : M×M→ℝ) (φ : CotangentBundle E M→CotangentBundle E M)
    (hg : GeneratesCotangentMap (E:=E) f φ) (z : M×M→M)
    (hz : ∀ x y : M,IsNondegenerateCriticalPoint (E:=E) (fun w : M => f (x,w)+f (w,y)) (z (x,y)) ∧
      ∀ w : M,mfderiv IE IR (fun r : M => f (x,r)+f (r,y)) w=0→w=z (x,y)) (x y : M) :
    φ (φ (⟨x,partialX (E:=E) (fun xy : M×M => f (xy.1,z xy)+f (z xy,xy.2)) x y⟩ : CotangentBundle E M))=
      ⟨y,-partialY (E:=E) (fun xy : M×M => f (xy.1,z xy)+f (z xy,xy.2)) x y⟩ :=
  ((actual_second_iterate_generates f φ hg z hz).2 _ _).2 ⟨rfl,rfl⟩

omit [FiniteDimensional ℝ E] in
theorem raw_coordinate_critical (g : M→ℝ) (hg : ContMDiff IE IR ∞ g)
    (q : M) (v : E) (hv : v∈(chartAt E q).target) :
    fderiv ℝ (g∘(chartAt E q).symm) v=0 ↔ mfderiv IE IR g ((chartAt E q).symm v)=0 :=
  coordinate_critical_iff g hg q v hv

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem raw_middle_balance (f : M×M→ℝ) (hf : ContMDiff 𝓘(ℝ,E×E) IR ∞ f) (x y z : M) :
    mfderiv IE IR (fun w : M => f (x,w)+f (w,y)) z=0 ↔
      (show E→L[ℝ]ℝ from partialY (E:=E) f x z)+(show E→L[ℝ]ℝ from partialX (E:=E) f z y)=0 :=
  middle_critical_iff f hf x y z

theorem raw_empty [IsEmpty M] (f : M×M→ℝ) (φ : CotangentBundle E M→CotangentBundle E M) :
    secondIterateGeneratingStatement (E:=E) f φ := second_iterate_generating_proposition_5_2 f φ
end General

theorem raw_zero_dimension {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin 0→ℝ) M]
    [IsManifold 𝓘(ℝ,Fin 0→ℝ) ∞ M]
    (f : M×M→ℝ) (φ : CotangentBundle (Fin 0→ℝ) M→CotangentBundle (Fin 0→ℝ) M) :
    secondIterateGeneratingStatement (E:=Fin 0→ℝ) f φ := second_iterate_generating_proposition_5_2 f φ

#print axioms raw_literal
#print axioms raw_expanded
#print axioms raw_selector_smooth
#print axioms raw_action_smooth
#print axioms raw_partialX
#print axioms raw_partialY
#print axioms raw_actual_graph
#print axioms raw_book_equation
#print axioms raw_coordinate_critical
#print axioms raw_middle_balance
#print axioms raw_empty
#print axioms raw_zero_dimension
end CannasSecondIterationRaw
