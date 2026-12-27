module

public import Mathlib.Order.Interval.Set.Nat
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.GCongr
public import Mathlib.Data.Nat.Nth
public import Mathlib.Algebra.Order.Archimedean.Basic

public section

open Finset
namespace Book880

def Rep (A : Set ℕ) (h n : ℕ) : Prop :=
  ∃ l : List ℕ, l.length ≤ h ∧ (∀ a ∈ l, a ∈ A) ∧ l.sum = n

def Basis (A : Set ℕ) (h : ℕ) : Prop :=
  A.Infinite ∧ (∃ N, ∀ n ≥ N, Rep A h n) ∧
    ∀ j < h, ∀ N, ∃ n ≥ N, ¬ Rep A j n

def restricted (A : Set ℕ) (h : ℕ) : Set ℕ :=
  {n | ∃ s : Finset ℕ, (∀ a ∈ s, a ∈ A) ∧ s.card ≤ h ∧ ∑ x ∈ s, x = n}

def bounded (B : Set ℕ) : Prop :=
  ∃ C N : ℕ, ∀ n ≥ N, ∃ b ∈ B, n ≤ b ∧ b ≤ n+C

lemma two {A : Set ℕ} (ha : Basis A 2) :
    ∃ N, ∀ n ≥ N, ∃ b ∈ restricted A 2, n ≤ b ∧ b ≤ n+1 := by
  obtain ⟨N,h⟩ := ha.2.1
  refine ⟨N+1, fun n hn => ?_⟩
  let b := n + (1 - n%2)
  have odd : b % 2 = 1 := by unfold b; omega
  obtain ⟨l,hl,hh,he⟩ := h b (by unfold b; omega)
  refine ⟨b, ?_, by unfold b; omega, by unfold b; omega⟩
  match l with
  | [] => simp at he; omega
  | [x] => exact ⟨{x}, by simpa using hh, by simp, by simpa using he⟩
  | [x,y] =>
    simp at he hh
    have hxy : x ≠ y := by omega
    exact ⟨{x,y}, by simp [hh], by simp [hxy], by simp [hxy,he]⟩
  | _::_::_::_ => simp at hl

/-- One interval and one spike per geometric scale. -/
def family (q : ℕ) : Set ℕ :=
  {x | x = 0 ∨ ∃ i : ℕ, q^i ≤ x ∧ (x ≤ 2*q^i ∨ x = 3*q^i)}

lemma cover {A : Set ℕ} {M : ℕ} (interval : ∀ a, M ≤ a → a ≤ 2*M → a ∈ A)
    (spike : 3*M ∈ A) (h n : ℕ) (lo : M ≤ n) (hi : n+M ≤ 3*h*M) :
    Rep A h n := by
  induction h generalizing n with
  | zero =>
    simp at hi
    exact ⟨[], by simp, by simp, by simp; omega⟩
  | succ h ih =>
    by_cases b : n ≤ 2*M
    · exact ⟨[n], by simp, by simpa using interval n lo b, by simp⟩
    have step (a : ℕ) (ha : a ∈ A) (l : a+M ≤ n) (u : n+M ≤ 3*h*M+a) :
        Rep A (h+1) n := by
      obtain ⟨t,ht,hmem,he⟩ := ih (n-a) (by omega) (by omega)
      refine ⟨a::t, by simpa using ht, ?_, by simp [he]; omega⟩
      simpa using And.intro ha hmem
    by_cases sm : n ≤ 4*M
    · have hp : 1 ≤ h := by
        by_contra! hz
        have : h = 0 := by omega
        subst h; simp at hi; omega
      have hh := Nat.mul_le_mul_right M hp
      apply step (n/2) (interval _ (by omega) (by omega)) (by omega)
      have : n ≤ 2*(n/2)+1 := by omega
      have z : n ≤ 2*M+n/2 := by omega
      nlinarith
    · apply step (3*M) spike (by omega)
      nlinarith

variable {q : ℕ}

lemma large (hq : 2 ≤ q) (t : ℕ) : t < q^t :=
  Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hq t)

lemma classify (hq : 4 ≤ q) (i a : ℕ) (ha : a ∈ family q) (h : a < q^(i+1)) :
    a ≤ 2*q^i ∨ a = 3*q^i := by
  rcases ha with rfl | ⟨j,hj,hb⟩
  · omega
  rcases lt_trichotomy j i with l|rfl|g
  · have z := Nat.pow_le_pow_right (by omega : 0 < q) (show j+1 ≤ i by omega)
    rw [pow_succ] at z
    left
    have : a ≤ 3*q^j := by omega
    nlinarith [Nat.mul_le_mul_left (q^j) hq]
  · exact hb
  · have z := Nat.pow_le_pow_right (by omega : 0 < q) (show i+1 ≤ j by omega)
    omega

lemma fincap {s : Finset ℕ} {T M : ℕ} (ht : ∀ x ∈ s, x ≤ 2*M ∨ x = T) (htm : T = 3*M) :
    ∑ x ∈ s, x ≤ s.card * (2*M) + M := by
  have he := sum_le_card_nsmul (s.erase T) id (2*M) (by
    intro x hx
    obtain ⟨ne,hx'⟩ := mem_erase.mp hx
    exact (ht x hx').resolve_right ne)
  simp only [id_eq, nsmul_eq_mul, Nat.cast_id] at he
  by_cases hh : T ∈ s
  · have hcard := card_erase_add_one hh
    have hs := sum_erase_add _ (fun x : ℕ => x) hh
    nlinarith [congrArg (fun t : ℕ => t*M) hcard]
  · rw [erase_eq_of_notMem hh] at he
    omega

theorem basis_family (h : ℕ) (hh : 3 ≤ h) :
    Basis (family (3*h-1)) h ∧ ¬bounded (restricted (family (3*h-1)) h) := by
  let q := 3*h-1
  change Basis (family q) h ∧ ¬bounded (restricted (family q) h)
  have qe : q+1 = 3*h := by unfold q; omega
  have hq : 4 ≤ q := by omega
  have next (i : ℕ) : q^(i+1) + q^i = 3*h*q^i := by rw [pow_succ, ← qe]; ring
  refine ⟨⟨?_,⟨1,?_⟩,?_⟩,?_⟩
  · exact Set.infinite_of_forall_exists_gt fun t =>
      ⟨q^t, Or.inr ⟨t, le_rfl, Or.inl (by omega)⟩, large (by omega) t⟩
  · intro n hn
    obtain ⟨i,l,u⟩ := exists_nat_pow_near hn (show 1 < q by omega)
    exact cover (M:=q^i) (fun a lo hi => Or.inr ⟨i,lo,Or.inl hi⟩)
      (Or.inr ⟨i,by omega,Or.inr rfl⟩) h n l (by rw [← next]; omega)
  · intro j hj N
    have big := large (show 2 ≤ q by omega) N
    let M := q^N
    have b : N < M := big
    have lt : 3*j*M+1 < q^(N+1) := by
      have h1 := Nat.mul_le_mul_right M (show j+1 ≤ h by omega)
      have h2 : q^(N+1)+M = 3*h*M := next N
      nlinarith
    refine ⟨max N (3*j*M+1), le_max_left _ _, ?_⟩
    rintro ⟨l,hl,ha,he⟩
    have nlt : l.sum < q^(N+1) := by rw [he]; have := large (show 2 ≤ q by omega) (N+1); omega
    have hz := l.sum_le_length_nsmul (3*M) (by
      intro x hx
      have hx' : x ≤ l.sum := List.single_le_sum (fun a _ => Nat.zero_le a) x hx
      have := classify hq N x (ha x hx) (by omega)
      unfold M; omega)
    rw [nsmul_eq_mul, Nat.cast_id] at hz
    have hbound := Nat.mul_le_mul_right (3*M) hl
    have low : 3*j*M+1 ≤ l.sum := by rw [he]; exact le_max_right _ _
    nlinarith
  · rintro ⟨C,N,hb⟩
    let i := C+N+1
    let M := q^i
    have big : C+N+1 < M := large (by omega) i
    have h3 := Nat.mul_le_mul_right M hh
    have he : q^(i+1)+M = 3*h*M := next i
    obtain ⟨b,⟨s,hs,sc,eq⟩,lo,hi⟩ := hb (h*(2*M)+M+1) (by omega)
    have blt : b < q^(i+1) := by nlinarith
    have c := fincap (s:=s) (M:=M) (T:=3*M) (fun x hx =>
      classify hq i x (hs x hx) (lt_of_le_of_lt
        (single_le_sum (f:=fun t : ℕ => t) (fun _ _ => Nat.zero_le _) hx) (by omega))) rfl
    have := Nat.mul_le_mul_right (2*M) sc
    omega

theorem erdos_880 : (∀ A, Basis A 2 → bounded (restricted A 2)) ∧
    ∀ h : ℕ, 3 ≤ h → ∃ A, Basis A h ∧ ¬bounded (restricted A h) :=
  ⟨fun _ h => ⟨1, two h⟩, fun h hh => ⟨_,basis_family h hh⟩⟩

def tri : ℕ → ℕ
  | 0 => 0
  | j+1 => tri j + j

lemma twice (j : ℕ) : 2*tri j + j = j*j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [tri]; nlinarith

lemma fill (j M B n : ℕ) (width : M+j ≤ B+1)
    (lo : j*M + tri j ≤ n) (hi : n + tri j ≤ j*B) :
    ∃ s : Finset ℕ, (∀ x ∈ s, M ≤ x ∧ x ≤ B) ∧ s.card = j ∧ ∑ x ∈ s, x = n := by
  induction j generalizing M n with
  | zero =>
    simp [tri] at hi
    exact ⟨∅,by simp,by simp,by simp [hi]⟩
  | succ j ih =>
    rw [tri] at lo hi
    let a := max M (n+tri j-j*B)
    have au : a+j ≤ B := by
      have : n+tri j+j ≤ j*B+B := by nlinarith
      unfold a; omega
    have al : a ≤ n := by
      have : tri j ≤ j*B := by nlinarith [twice j]
      have : M ≤ n := by nlinarith
      unfold a; omega
    have rest : j*(a+1) + tri j ≤ n-a := by
      have e : n-a+a = n := Nat.sub_add_cancel al
      by_cases hm : a = M
      · rw [hm] at e ⊢; nlinarith
      · have z : n-a+tri j = j*B := by unfold a at *; omega
        nlinarith [twice j,Nat.mul_le_mul_left j au]
    obtain ⟨s,hs,hc,he⟩ := ih (a+1) (n-a) (by omega) rest (by unfold a at *; omega)
    have ha : a ∉ s := fun h => by have := hs a h; omega
    refine ⟨insert a s,?_,by rw [card_insert_of_notMem ha,hc],by rw [sum_insert ha,he];omega⟩
    intro x hx
    rcases mem_insert.mp hx with rfl|h
    · exact ⟨le_max_left _ _,by omega⟩
    · have := hs x h; unfold a at *; omega

lemma cap (s : Finset ℕ) (B : ℕ) (hs : ∀ x ∈ s, x ≤ B) :
    (∑ x ∈ s, x) + tri s.card ≤ s.card*B := by
  induction s using Finset.induction_on_max generalizing B with
  | empty => simp [tri]
  | insert a s lt ih =>
    have ne : a ∉ s := fun h => (lt a h).false
    rw [sum_insert ne,card_insert_of_notMem ne,tri]
    have le := hs a (mem_insert_self _ _)
    by_cases hb : B = 0
    · have : s = ∅ := eq_empty_iff_forall_notMem.mpr fun x h => by have := lt x h; omega
      simp [this,tri,show a=0 by omega]
    have h := ih (B-1) fun x hx => by have := lt x hx; omega
    nlinarith [congrArg (fun y => s.card*y) (show B-1+1=B by omega)]

lemma coverDistinct (k M n : ℕ) (hk : 1 ≤ k) (big : k*k ≤ M)
    (lo : M ≤ n) (hi : n+tri k ≤ k*(2*M)) :
    ∃ s : Finset ℕ, (∀ x ∈ s, M ≤ x ∧ x ≤ 2*M) ∧ s.card ≤ k ∧ ∑ x ∈ s, x = n := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases l : (k+1)*M+tri (k+1) ≤ n
    · obtain ⟨s,h,c,e⟩ := fill (k+1) M (2*M) n (by nlinarith) l hi
      exact ⟨s,h,c.le,e⟩
    have kp : 1 ≤ k := by
      by_contra! h
      have : k = 0 := by omega
      simp [this,tri] at l; omega
    have e : n+tri k ≤ k*(2*M) := by
      rw [tri] at l
      by_cases t : k = 1
      · subst k; norm_num [tri] at *; omega
      have : 2*M ≤ k*M := Nat.mul_le_mul_right M (by omega)
      nlinarith [twice k]
    obtain ⟨s,h,c,u⟩ := ih kp (by nlinarith) e
    exact ⟨s,h,by omega,u⟩

theorem exact_block (hq : 4 ≤ q) (i k n : ℕ) (hk : 2 ≤ k)
    (big : k*k ≤ q^i) (lo : q^i ≤ n) (hi : n < q^(i+1)) :
    n ∈ restricted (family q) k ↔ n + tri (k-1) ≤ (2*k+1)*q^i := by
  let M := q^i
  change k*k ≤ M at big
  change M ≤ n at lo
  change _ ↔ _ ≤ (2*k+1)*M
  have mp : 0 < M := by nlinarith
  have km : k ≤ M := by nlinarith
  have sub (x : ℕ) (l : M ≤ x) (u : x ≤ 2*M) : x ∈ family q :=
    Or.inr ⟨i,l,Or.inl u⟩
  constructor
  · rintro ⟨s,hs,sc,eq⟩
    let t := s.erase (3*M)
    have hcap := cap t (2*M) (by
      intro x hx
      obtain ⟨ne,mem⟩ := mem_erase.mp hx
      have hx' : x ≤ ∑ y ∈ s, y := single_le_sum (f:=fun y : ℕ => y) (fun _ _ => Nat.zero_le _) mem
      exact (classify hq i x (hs x mem) (by omega)).resolve_right ne)
    have small : 2*tri (k-1) ≤ M := by
      have : k-1 ≤ k := by omega
      nlinarith [twice (k-1)]
    by_cases sp : 3*M ∈ s
    · have c : t.card + 1 = s.card := card_erase_add_one sp
      have e : (∑ x ∈ t, x)+3*M = n := (sum_erase_add s (fun x => x) sp).trans eq
      by_cases full : t.card = k-1
      · have z : t.card + 1 = k := by omega
        rw [← full]
        nlinarith [congrArg (fun y => y*M) z]
      · nlinarith [Nat.mul_le_mul_right M (show t.card+2 ≤ k by omega)]
    · have tt : t = s := erase_eq_of_notMem sp
      rw [tt] at hcap
      nlinarith [Nat.mul_le_mul_right M sc]
  · intro bound
    by_cases b : n+tri k ≤ k*(2*M)
    · obtain ⟨s,h,c,e⟩ := coverDistinct k M n (by omega) big lo b
      exact ⟨s,fun x hx => sub x (h x hx).1 (h x hx).2,c,e⟩
    have l : M ≤ n-3*M := by
      by_cases t : k = 2
      · subst k; rw [show tri 2 = 1 by rfl] at b; omega
      exact Nat.le_sub_of_add_le (by nlinarith [twice k,Nat.mul_le_mul_right M (show 3 ≤ k by omega)])
    have e : (k-1)*M + M = k*M := by
      rw [← Nat.succ_mul, show (k-1).succ = k by omega]
    have u : n-3*M+tri (k-1) ≤ (k-1)*(2*M) := by
      nlinarith [Nat.sub_add_cancel (show 3*M ≤ n by omega)]
    obtain ⟨s,h,c,v⟩ := coverDistinct (k-1) M (n-3*M) (by omega) (by nlinarith) l u
    have ne : 3*M ∉ s := fun h' => by have := h (3*M) h'; omega
    refine ⟨insert (3*M) s,?_,by rw [card_insert_of_notMem ne];omega,by rw [sum_insert ne,v];omega⟩
    intro x hx
    rcases mem_insert.mp hx with rfl|h'
    · exact Or.inr ⟨i,by change M ≤ 3*M;omega,Or.inr rfl⟩
    · exact sub x (h x h').1 (h x h').2

/-- The final missing interval at each sufficiently large scale. -/
theorem missing (hq : 4 ≤ q) (i k : ℕ) (hk : 2 ≤ k) (big : k*k ≤ q^i) :
    {n | q^i ≤ n ∧ n < q^(i+1) ∧ n ∉ restricted (family q) k} =
    Set.Ico ((2*k+1)*q^i - tri (k-1) + 1) (q^(i+1)) := by
  have t : tri (k-1) ≤ q^i := by nlinarith [twice (k-1),Nat.sub_le k 1]
  have m : 2*q^i ≤ (2*k+1)*q^i := Nat.mul_le_mul_right _ (by omega)
  ext n
  simp only [Set.mem_ofPred_eq,Set.mem_Ico]
  by_cases l : q^i ≤ n
  · by_cases u : n < q^(i+1)
    · rw [exact_block hq i k n hk big l u]; omega
    · omega
  · omega

theorem gap_count (h i : ℕ) (hh : 3 ≤ h) (big : h*h ≤ (3*h-1)^i) :
    Set.ncard {n | (3*h-1)^i ≤ n ∧ n < (3*h-1)^(i+1) ∧
      n ∉ restricted (family (3*h-1)) h} = (h-2)*(3*h-1)^i + tri (h-1) - 1 := by
  rw [missing (by omega) i h (by omega) big,Set.ncard_Ico_nat]
  have t : tri (h-1) ≤ (3*h-1)^i := by nlinarith [twice (h-1),Nat.sub_le h 1]
  have u := Nat.mul_le_mul_right ((3*h-1)^i) (show 1 ≤ 2*h+1 by omega)
  have e : (3*h-1)^(i+1) = (2*h+1)*(3*h-1)^i + (h-2)*(3*h-1)^i := by
    rw [← Nat.add_mul,pow_succ',show 2*h+1+(h-2)=3*h-1 by omega]
  omega

def coversTail (S : Set ℕ) := ∃ N : ℕ, ∀ n ≥ N, n ∈ S

lemma locate (hq : 4 ≤ q) (k n : ℕ) (hn : q^(k*k) ≤ n) :
    ∃ i : ℕ, k*k ≤ q^i ∧ q^i ≤ n ∧ n < q^(i+1) := by
  have b := large (show 2 ≤ q by omega) (k*k)
  obtain ⟨i,l,u⟩ := exists_nat_pow_near (show 1 ≤ n by omega) (show 1 < q by omega)
  have t : k*k ≤ i := by
    by_contra! e
    have := Nat.pow_le_pow_right (show 0 < q by omega) (show i+1 ≤ k*k by omega)
    omega
  exact ⟨i,t.trans (large (by omega) i).le,l,u⟩

theorem bounded_iff (hq : 4 ≤ q) (k : ℕ) :
    bounded (restricted (family q) k) ↔ q ≤ 2*k+1 := by
  constructor
  · rintro ⟨C,N,hb⟩
    by_contra! bad
    let i := C+N+1
    let M := q^i
    have big : C+N+1 < M := large (by omega) i
    obtain ⟨b,⟨s,hs,sc,eq⟩,lo,hi⟩ := hb (k*(2*M)+M+1) (by omega)
    have blt : b < q^(i+1) := by
      rw [pow_succ]
      change b < M*q
      nlinarith [Nat.mul_le_mul_left M (show 2*k+2 ≤ q by omega)]
    have c := fincap (s:=s) (M:=M) (T:=3*M) (fun x hx =>
      classify hq i x (hs x hx) (lt_of_le_of_lt
        (single_le_sum (f:=fun t : ℕ => t) (fun _ _ => Nat.zero_le _) hx) (by omega))) rfl
    have := Nat.mul_le_mul_right (2*M) sc
    omega
  · intro h
    refine ⟨tri (k-1),q^(k*k),fun n hn => ?_⟩
    obtain ⟨i,b,l,u⟩ := locate hq k n hn
    by_cases e : n ∈ restricted (family q) k
    · exact ⟨n,e,le_rfl,by omega⟩
    have z := mt (exact_block hq i k n (by omega) b l u).mpr e
    refine ⟨q^(i+1),⟨{q^(i+1)},?_,by simp;omega,by simp⟩,u.le,?_⟩
    · intro x hx
      rw [mem_singleton.mp hx]
      exact Or.inr ⟨i+1,le_rfl,Or.inl (by omega)⟩
    · rw [pow_succ, Nat.mul_comm (q^i)]
      exact (Nat.mul_le_mul_right _ h).trans (le_of_not_ge z)

theorem tail_iff (hq : 4 ≤ q) (k : ℕ) :
    coversTail (restricted (family q) k) ↔
      q ≤ 2*k ∨ (q = 2*k+1 ∧ tri (k-1) ≤ 1) := by
  constructor
  · rintro ⟨N,b⟩
    have h := (bounded_iff hq k).mp ⟨0,N,fun n hn => ⟨n,b n hn,le_rfl,by omega⟩⟩
    by_cases c : q ≤ 2*k
    · exact Or.inl c
    have e : q = 2*k+1 := by omega
    refine Or.inr ⟨e,?_⟩
    let i := N+k*k
    have big := large (show 2 ≤ q by omega) i
    have t := Nat.pow_le_pow_right (show 0 < q by omega) (show i ≤ i+1 by omega)
    have next : q^i < q^(i+1) := by
      rw [pow_succ]; nlinarith
    have z := (exact_block hq i k (q^(i+1)-1) (by omega)
      (by unfold i at *;omega) (by omega) (by omega)).mp (b _ (by unfold i at *;omega))
    rw [← e,← pow_succ'] at z
    omega
  · intro h
    refine ⟨q^(k*k),fun n hn => ?_⟩
    obtain ⟨i,b,l,u⟩ := locate hq k n hn
    apply (exact_block hq i k n (by omega) b l u).mpr
    rw [pow_succ'] at u
    rcases h with h|⟨e,z⟩
    · have c : tri (k-1) ≤ k*k := by
        nlinarith [twice (k-1),Nat.sub_le k 1]
      nlinarith [Nat.mul_le_mul_right (q^i) h]
    · rw [← e]; omega

theorem thresholds (hq : 8 ≤ q) (k : ℕ) :
    (bounded (restricted (family q) k) ↔ q/2 ≤ k) ∧
    (coversTail (restricted (family q) k) ↔ (q+1)/2 ≤ k) := by
  rw [bounded_iff (by omega),tail_iff (by omega)]
  have h : q = 2*k+1 → 1 < tri (k-1) := by
    intro e
    have : 3 ≤ k-1 := by omega
    nlinarith [twice (k-1)]
  omega

/-- At the two exceptional odd scales the terminal interval is empty. -/
theorem thresholds_small (hq : 4 ≤ q) (hs : q ≤ 7) (k : ℕ) :
    (bounded (restricted (family q) k) ↔ q/2 ≤ k) ∧
    (coversTail (restricted (family q) k) ↔ q/2 ≤ k) := by
  rw [bounded_iff hq, tail_iff hq]
  have edge : q = 2*k+1 → tri (k-1) ≤ 1 := by
    intro he
    have hk : k = 2 ∨ k = 3 := by omega
    rcases hk with rfl | rfl <;> decide
  omega

/-- The two cutoffs for every scale ratio used in the paper. -/
theorem thresholds_all (hq : 4 ≤ q) (k : ℕ) :
    (bounded (restricted (family q) k) ↔ q/2 ≤ k) ∧
    (coversTail (restricted (family q) k) ↔
      (if q ≤ 7 then q/2 else (q+1)/2) ≤ k) := by
  by_cases hs : q ≤ 7
  · rw [ite_eq_left hs]
    exact thresholds_small hq hs k
  · rw [ite_eq_right hs]
    exact thresholds (by omega) k

/-- For q = 11 the five-term sumset misses just the last five integers
of each late block, and the six-term sumset misses none. -/
theorem eleven (i : ℕ) (big : 36 ≤ 11^i) :
    {n | 11^i ≤ n ∧ n < 11^(i+1) ∧ n ∉ restricted (family 11) 5} =
      Set.Ico (11^(i+1)-5) (11^(i+1)) ∧
    {n | 11^i ≤ n ∧ n < 11^(i+1) ∧ n ∉ restricted (family 11) 6} = ∅ := by
  rw [missing (by decide : 4 ≤ 11) i 5 (by decide) (by omega),
      missing (by decide : 4 ≤ 11) i 6 (by decide) (by omega), pow_succ]
  constructor
  · have h : tri (5-1) = 6 := by decide
    rw [h]
    congr 1
    omega
  · have h : tri (6-1) = 10 := by decide
    rw [h]
    exact Set.Ico_eq_empty_of_le (by omega)

end Book880
#print axioms Book880.erdos_880
#print axioms Book880.basis_family
#print axioms Book880.exact_block
#print axioms Book880.thresholds
#print axioms Book880.bounded_iff
#print axioms Book880.tail_iff
#print axioms Book880.missing
#print axioms Book880.gap_count
#print axioms Book880.thresholds_small
#print axioms Book880.thresholds_all
#print axioms Book880.eleven
