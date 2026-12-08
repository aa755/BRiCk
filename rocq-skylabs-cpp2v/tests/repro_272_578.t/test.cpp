#include <initializer_list>
#include <cstddef>

// Regression tests for BRiCk #578 (CTAD functional cast / deduction guide)
// and BRiCk #272 (structured bindings over tuple-protocol reference wrapper
// & range-for over std::initializer_list).

template <typename T, std::size_t N>
struct my_array {
  T data[N];
};

template <typename T, typename... U>
my_array(T, U...) -> my_array<T, 1 + sizeof...(U)>;

static constexpr int count_true(my_array<bool, 3> arr) {
  int n = 0;
  for (std::size_t i = 0; i < 3; ++i) {
    if (arr.data[i]) {
      ++n;
    }
  }
  return n;
}

int ctad_constexpr_array() {
  constexpr bool a = true;
  constexpr bool b = false;
  constexpr bool c = true;
  constexpr int n = count_true(my_array{a, b, c});
  return n;
}

template <typename A, typename B>
struct ref_pair {
  A first;
  B second;
};

template <typename A, typename B>
ref_pair(A, B) -> ref_pair<A, B>;

int ctad_struct_deduction() {
  int x = 10;
  int y = 32;
  auto p = ref_pair{&x, &y};
  return *p.first + *p.second;
}

namespace std {
template <typename T>
struct tuple_size;
template <std::size_t I, typename T>
struct tuple_element;

template <typename A, typename B>
struct tuple_size<ref_pair<A, B>> {
  static constexpr std::size_t value = 2;
};

template <typename A, typename B>
struct tuple_element<0, ref_pair<A, B>> {
  using type = A;
};

template <typename A, typename B>
struct tuple_element<1, ref_pair<A, B>> {
  using type = B;
};
} // namespace std

template <std::size_t I, typename A, typename B>
auto get(ref_pair<A, B> &&p) -> typename std::tuple_element<I, ref_pair<A, B>>::type {
  if constexpr (I == 0) {
    return p.first;
  } else {
    return p.second;
  }
}

static ref_pair<const int &, int &> make_pair_refs(const int &a, int &b) {
  return ref_pair<const int &, int &>{a, b};
}

int structured_binding_tuple_refs() {
  const int x = 7;
  int y = 5;
  auto &&[a, b] = make_pair_refs(x, y);
  b = a + b;
  return y;
}

int range_for_init_list() {
  int acc = 0;
  for (int x : {1, 2, 3, 4}) {
    acc += x;
  }
  return acc;
}

int lambda_if_constexpr() {
  constexpr bool flag = true;
  int x = 10;
  auto f = [&] {
    if constexpr (flag) {
      return x + 1;
    } else {
      return x - 1;
    }
  };
  return f();
}
