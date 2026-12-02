#include <boost/graph/adjacency_list.hpp>
#include <boost/graph/max_cardinality_matching.hpp>
#include <iostream>
#include <vector>

// Read the undirected divisor-sum graphs emitted by archive.py.
int main() {
    using Graph = boost::adjacency_list<boost::vecS, boost::vecS, boost::undirectedS>;
    int multiplier, vertices, edges;
    while (std::cin >> multiplier >> vertices >> edges) {
        Graph graph(vertices);
        for (int i = 0; i < edges; ++i) {
            int source, target;
            if (!(std::cin >> source >> target)) return 1;
            boost::add_edge(source, target, graph);
        }
        std::vector<Graph::vertex_descriptor> partners(vertices);
        auto map = boost::make_iterator_property_map(partners.begin(), get(boost::vertex_index, graph));
        if (!boost::checked_edmonds_maximum_cardinality_matching(graph, map)) return 1;
        std::cout << multiplier << " " << vertices << " " << boost::matching_size(graph, map) << "\n";
    }
    return !std::cin.eof();
}
